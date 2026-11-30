-- Prove2me | solution 1 for PauliMixedness.Randomized.Aux.protocol_combine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:07:05.28335+00:00
-- url     : https://prove2.me/submissions/36c3524d-aef6-43ad-8367-0c93177cd92a

import Definitions.hex_b5.hex_e9.Def_PauliMixedness_Randomized_Protocol

open PauliMixedness.Randomized

namespace PMAux.PCc

lemma mass_nonneg {Ω : Type*} (p : PMF Ω) (x : Ω) : 0 ≤ mass p x := ENNReal.toReal_nonneg

lemma sum_mass {Ω : Type*} [Fintype Ω] (p : PMF Ω) : ∑ x, mass p x = 1 := by
  unfold mass
  rw [← ENNReal.toReal_sum (fun x _ => p.apply_ne_top x)]
  have := p.tsum_coe
  rw [tsum_fintype] at this
  rw [this]; simp

lemma sum_prod_outcome {N n : ℕ} (ρ : Operator N) (h1 : ∀ P : Setting N, ∑ x, outcomeMass ρ P x = 1)
    (s : Schedule N n) : ∑ x : Fin n → Cube N, ∏ j, outcomeMass ρ (s j) (x j) = 1 := by
  rw [← Fintype.prod_sum (fun j y => outcomeMass ρ (s j) y)]
  simp [h1]

variable {K : ℕ} (n : Fin K → ℕ)

/-- split a function on the concatenated index into its blocks. -/
def splitE (α : Type) : (Fin (∑ r, n r) → α) ≃ ((r : Fin K) → Fin (n r) → α) :=
  ((finSigmaFinEquiv).arrowCongr (Equiv.refl α)).symm.trans
    (Equiv.piCurry (fun (r : Fin K) (_ : Fin (n r)) => α))

lemma splitE_apply (α : Type) (s : Fin (∑ r, n r) → α) (r : Fin K) (j : Fin (n r)) :
    splitE n α s r j = s (finSigmaFinEquiv ⟨r, j⟩) := rfl

lemma prod_split (g : Fin (∑ r, n r) → ℝ) :
    ∏ i, g i = ∏ r, ∏ j : Fin (n r), g (finSigmaFinEquiv ⟨r, j⟩) := by
  rw [← Fintype.prod_equiv finSigmaFinEquiv (fun σ => g (finSigmaFinEquiv σ)) g (fun _ => rfl)]
  rw [Fintype.prod_sigma]

lemma key {α β : Type} [Fintype α] [Fintype β]
    (G : (r : Fin K) → (Fin (n r) → α) → (Fin (n r) → β) → ℝ) :
    ∑ s : Fin (∑ r, n r) → α, ∑ x : Fin (∑ r, n r) → β,
      ∏ r, G r (splitE n α s r) (splitE n β x r) =
    ∏ r, ∑ t, ∑ u, G r t u := by
  rw [Fintype.sum_equiv (splitE n α) _ (fun t => ∑ x : Fin (∑ r, n r) → β,
      ∏ r, G r (t r) (splitE n β x r)) (fun _ => rfl)]
  have : ∀ t : (r : Fin K) → Fin (n r) → α, (∑ x : Fin (∑ r, n r) → β,
      ∏ r, G r (t r) (splitE n β x r)) = ∏ r, ∑ u, G r (t r) u := by
    intro t
    rw [Fintype.sum_equiv (splitE n β) _ (fun u => ∏ r, G r (t r) (u r)) (fun _ => rfl)]
    rw [Fintype.prod_sum]
  simp_rw [this]
  rw [Fintype.prod_sum]

end PMAux.PCc

open PMAux.PCc in
theorem solution {N K : ℕ} (n : Fin K → ℕ) (A : (r : Fin K) → PauliProtocol N (n r))
    (F : (Fin K → Bool) → Set.Icc (0 : ℝ) 1) :
    ∃ B : PauliProtocol N (∑ r, n r), ∀ ρ : Operator N,
      (∀ P : Setting N, ∑ x, outcomeMass ρ P x = 1) →
      acceptProbability B ρ = ∑ c : Fin K → Bool,
        (∏ r, if c r then acceptProbability (A r) ρ else 1 - acceptProbability (A r) ρ) *
          (F c : ℝ) := by
  classical
  let f : Schedule N (∑ r, n r) → ENNReal := fun s => ∏ r, (A r).scheduleLaw (splitE n _ s r)
  have hf : ∑ s, f s = 1 := by
    simp only [f]
    rw [Fintype.sum_equiv (splitE n (Setting N)) _ (fun t => ∏ r, (A r).scheduleLaw (t r))
      (fun _ => rfl)]
    rw [← Fintype.prod_sum (fun r y => (A r).scheduleLaw y)]
    apply Finset.prod_eq_one; intro r _
    have := (A r).scheduleLaw.tsum_coe
    rwa [tsum_fintype] at this
  let a : (r : Fin K) → Schedule N (∑ r, n r) → (Fin (∑ r, n r) → Cube N) → ℝ :=
    fun r s x => ((A r).accept (splitE n _ s r) (splitE n _ x r) : ℝ)
  have ha0 : ∀ r s x, 0 ≤ a r s x := fun r s x => ((A r).accept _ _).2.1
  have ha1 : ∀ r s x, a r s x ≤ 1 := fun r s x => ((A r).accept _ _).2.2
  have hbool : ∀ (r : Fin K) s x, ∑ b : Bool, (if b then a r s x else 1 - a r s x) = 1 := by
    intro r s x; simp
  let k : Schedule N (∑ r, n r) → (Fin (∑ r, n r) → Cube N) → ℝ := fun s x =>
    ∑ c : Fin K → Bool, (∏ r, if c r then a r s x else 1 - a r s x) * (F c : ℝ)
  have hk0 : ∀ s x, 0 ≤ k s x := by
    intro s x
    apply Finset.sum_nonneg; intro c _
    apply mul_nonneg _ (F c).2.1
    apply Finset.prod_nonneg; intro r _
    split_ifs
    · exact ha0 r s x
    · linarith [ha1 r s x]
  have hk1 : ∀ s x, k s x ≤ 1 := by
    intro s x
    calc k s x ≤ ∑ c : Fin K → Bool, (∏ r, if c r then a r s x else 1 - a r s x) := by
          apply Finset.sum_le_sum; intro c _
          apply mul_le_of_le_one_right _ (F c).2.2
          apply Finset.prod_nonneg; intro r _
          split_ifs
          · exact ha0 r s x
          · linarith [ha1 r s x]
      _ = 1 := by
          have hh := Fintype.prod_sum (fun r (b : Bool) => if b = true then a r s x else 1 - a r s x)
          beta_reduce at hh
          rw [← hh]
          simp
  let B : PauliProtocol N (∑ r, n r) :=
    { scheduleLaw := PMF.ofFintype f hf
      accept := fun s x => ⟨k s x, hk0 s x, hk1 s x⟩ }
  refine ⟨B, ?_⟩
  intro ρ h1
  have hmass : ∀ s, mass B.scheduleLaw s = ∏ r, mass (A r).scheduleLaw (splitE n _ s r) := by
    intro s
    show (f s).toReal = _
    simp only [f, mass]
    rw [ENNReal.toReal_prod]
  unfold acceptProbability
  -- pointwise expansion
  have hpt : ∀ s x, mass B.scheduleLaw s * ((∏ j, outcomeMass ρ (s j) (x j)) * (B.accept s x : ℝ)) =
      ∑ c : Fin K → Bool, (F c : ℝ) * ∏ r, (mass (A r).scheduleLaw (splitE n _ s r) *
        ((∏ j, outcomeMass ρ (splitE n _ s r j) (splitE n _ x r j)) *
          (if c r then ((A r).accept (splitE n _ s r) (splitE n _ x r) : ℝ)
            else 1 - ((A r).accept (splitE n _ s r) (splitE n _ x r) : ℝ)))) := by
    intro s x
    rw [hmass, prod_split n (fun i => outcomeMass ρ (s i) (x i))]
    show _ * (_ * k s x) = _
    simp only [k, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro c _
    simp only [Finset.prod_mul_distrib, a, splitE_apply]
    ring
  simp_rw [Finset.mul_sum, hpt]
  rw [Finset.sum_congr rfl (fun s _ => Finset.sum_comm), Finset.sum_comm]
  apply Finset.sum_congr rfl; intro c _
  simp only [← Finset.mul_sum]
  rw [mul_comm]
  congr 1
  rw [key n (fun r t u => mass (A r).scheduleLaw t * ((∏ j, outcomeMass ρ (t j) (u j)) *
          (if c r then ((A r).accept t u : ℝ) else 1 - ((A r).accept t u : ℝ))))]
  apply Finset.prod_congr rfl; intro r _
  split_ifs with hc
  · simp only [Finset.mul_sum]
  · have ht : ∀ t : Schedule N (n r), ∑ u : Fin (n r) → Cube N, mass (A r).scheduleLaw t *
        ((∏ j, outcomeMass ρ (t j) (u j)) * (1 - ((A r).accept t u : ℝ))) =
        mass (A r).scheduleLaw t - mass (A r).scheduleLaw t *
          ∑ u, (∏ j, outcomeMass ρ (t j) (u j)) * ((A r).accept t u : ℝ) := by
      intro t
      have := sum_prod_outcome ρ h1 t
      calc _ = ∑ u : Fin (n r) → Cube N, (mass (A r).scheduleLaw t * (∏ j, outcomeMass ρ (t j) (u j)) -
            mass (A r).scheduleLaw t * ((∏ j, outcomeMass ρ (t j) (u j)) * ((A r).accept t u : ℝ))) := by
            apply Finset.sum_congr rfl; intro u _; ring
        _ = mass (A r).scheduleLaw t * ∑ u : Fin (n r) → Cube N, (∏ j, outcomeMass ρ (t j) (u j)) -
            mass (A r).scheduleLaw t * ∑ u, ((∏ j, outcomeMass ρ (t j) (u j)) * ((A r).accept t u : ℝ)) := by
            rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
        _ = _ := by rw [this, mul_one]
    rw [Finset.sum_congr rfl (fun t _ => ht t), Finset.sum_sub_distrib, sum_mass]
