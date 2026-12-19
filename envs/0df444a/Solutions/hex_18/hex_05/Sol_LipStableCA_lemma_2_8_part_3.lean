-- Prove2me | solution 1 for LipStableCA.lemma_2_8_part_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:51.951732+00:00
-- url     : https://prove2.me/submissions/f0568fe7-766b-469c-84d2-f49fe8566e47

import Definitions.hex_3a.hex_25.Def_LipStableCA_IsLipschitz

open LipStableCA

private theorem costs_nonneg {n m : ℕ} (p q : Alloc n m → ℝ) :
    BddBelow {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hγ.1 x) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem costs_ne {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    Set.Nonempty {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
  · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
  · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]

private theorem emd_triangle {n m : ℕ} {p q r : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r) :
    emd p r ≤ emd p q + emd q r := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (costs_ne hp hq)
  rintro _ ⟨γ,hγ,rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf (costs_ne hq hr)
  rintro _ ⟨δ,hδ,rfl⟩
  rw [sub_le_iff_le_add]
  let g := fun S U T => γ (S,U) * δ (U,T) / q U
  have gn : ∀ S U T, 0 ≤ g S U T := fun S U T => div_nonneg (mul_nonneg (hγ.1 _) (hδ.1 _)) (hq.1 _)
  have grow : ∀ S U, ∑ T, g S U T = γ (S,U) := by
    intro S U
    simp only [g, ← Finset.sum_div, ← Finset.mul_sum, hδ.2.1]
    by_cases h : q U = 0
    · have hb := Finset.single_le_sum (f := fun S => γ (S,U)) (fun _ _ => hγ.1 _) (Finset.mem_univ S)
      rw [hγ.2.2,h] at hb
      simp [h,le_antisymm hb (hγ.1 _)]
    · exact mul_div_cancel_right₀ _ h
  have gcol : ∀ U T, ∑ S, g S U T = δ (U,T) := by
    intro U T
    simp only [g, ← Finset.sum_div, ← Finset.sum_mul, hγ.2.2]
    by_cases h : q U = 0
    · have hb := Finset.single_le_sum (f := fun T => δ (U,T)) (fun _ _ => hδ.1 _) (Finset.mem_univ T)
      rw [hδ.2.1,h] at hb
      simp [h,le_antisymm hb (hδ.1 _)]
    · rw [mul_comm, mul_div_cancel_right₀ _ h]
  let η := fun x : Alloc n m × Alloc n m => ∑ U, g x.1 U x.2
  have he : IsCoupling p r η := by
    refine ⟨fun _ => Finset.sum_nonneg (fun _ _ => gn _ _ _), ?_, ?_⟩
    · intro S
      change ∑ T, ∑ U, g S U T = _
      rw [Finset.sum_comm]
      simp only [grow, hγ.2.1]
    · intro T
      change ∑ S, ∑ U, g S U T = _
      rw [Finset.sum_comm]
      simp only [gcol, hδ.2.2]
  apply le_trans (csInf_le (costs_nonneg p r) ⟨η,he,rfl⟩)
  have ht : ∀ S U T : Alloc n m, l1Dist S T ≤ l1Dist S U + l1Dist U T := by
    intro S U T
    simp only [l1Dist, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  calc
    _ ≤ ∑ S, ∑ T, ∑ U, g S U T * (l1Dist U T + l1Dist S U) := by
      rw [couplingCost,Fintype.sum_prod_type]
      simp only [η, Finset.sum_mul]
      apply Finset.sum_le_sum; intro S _
      apply Finset.sum_le_sum; intro T _
      apply Finset.sum_le_sum; intro U _
      rw [add_comm]
      exact mul_le_mul_of_nonneg_left (ht _ _ _) (gn _ _ _)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, couplingCost, Fintype.sum_prod_type]
      congr 1
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext T; rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, gcol]
        rw [Finset.sum_comm]
      · conv_lhs => arg 2; ext S; rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, grow]

private theorem emd_diag {n m : ℕ} {p : Alloc n m → ℝ} (hp : IsLaw p) : emd p p ≤ 0 := by
  let γ := fun x : Alloc n m × Alloc n m => if x.1 = x.2 then p x.1 else 0
  have hγ : IsCoupling p p γ := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · unfold γ; split; exact hp.1 _; exact le_rfl
    · intro S; simp [γ]
    · intro T; simp [γ]
  apply csInf_le (costs_nonneg p p)
  exact ⟨γ,hγ,by simp [couplingCost,Fintype.sum_prod_type,γ,ite_mul,l1Dist]⟩

theorem solution {n m : ℕ} (P : Profile n m → Alloc n m → ℝ)
    (hP : ∀ v, IsProfile v → IsLaw (P v)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (i : Fin n) (v w : Profile n m), IsProfile v → IsProfile w → (∀ h, h ≠ i → v h = w h) →
      deltaI v w i ≠ ⊤ → emd (P v) (P w) ≤ K * (deltaI v w i).toReal) :
    IsLipschitz P K := by
  intro v w hv hw hfin
  have hδ : ∀ i, deltaI v w i ≠ ⊤ := fun i => ne_top_of_le_ne_top hfin
    (Finset.single_le_sum (f := deltaI v w) (fun _ _ => bot_le) (Finset.mem_univ i))
  let u := fun (A : Finset (Fin n)) (i : Fin n) => if i ∈ A then w i else v i
  have hu : ∀ A, IsProfile (u A) := by
    intro A i
    unfold u
    split
    · exact hw i
    · exact hv i
  have step : ∀ A, emd (P v) (P (u A)) ≤ K * ∑ i ∈ A, (deltaI v w i).toReal := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa [u] using emd_diag (hP _ hv)
    | @insert i A hi ih =>
      have he : deltaI (u A) (u (insert i A)) i = deltaI v w i := by simp [deltaI,u,hi]
      have hd := h i _ _ (hu A) (hu (insert i A)) (fun j hj => by simp [u,hj]) (by rw [he]; exact hδ i)
      rw [he] at hd
      rw [Finset.sum_insert hi, add_comm, mul_add]
      exact (emd_triangle (hP _ hv) (hP _ (hu A)) (hP _ (hu (insert i A)))).trans (add_le_add ih hd)
  rw [profileDist, ENNReal.toReal_sum (fun i _ => hδ i)]
  simpa [u] using step Finset.univ
