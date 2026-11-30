-- Prove2me | solution 1 for IDPDilation.claim_16_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:45:38.328381+00:00
-- url     : https://prove2.me/submissions/f8bc71c2-2040-468e-aff4-db2c76bbfba7

import Mathlib
section
open Matrix
namespace IDPDilation.L16Aux
theorem abs_pair_le (e1 e2 δ : ℤ) (h : (0 ≤ δ ∧ δ ≤ e2 - e1) ∨ (e2 - e1 ≤ δ ∧ δ ≤ 0)) :
    |e1 + δ| + |e2 - δ| ≤ |e1| + |e2| := by
  rcases abs_cases (e1 + δ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (e2 - δ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases e1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases e2 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
theorem abs_pair_lt (e1 e2 δ : ℤ) (he1 : e1 < 0) (he2 : 0 < e2) (hδ : 0 < δ)
    (hδ2 : δ < e2 - e1) :
    |e1 + δ| + |e2 - δ| < |e1| + |e2| := by
  rcases abs_cases (e1 + δ) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
  rcases abs_cases (e2 - δ) with ⟨h2, _⟩ | ⟨h2, _⟩ <;>
  rcases abs_cases e1 with ⟨h3, _⟩ | ⟨h3, _⟩ <;>
  rcases abs_cases e2 with ⟨h4, _⟩ | ⟨h4, _⟩ <;> omega
theorem conf_between (g x : ℤ) (h1 : 0 ≤ g * x) (h2 : |g| ≤ |x|) :
    (0 ≤ g ∧ g ≤ x) ∨ (x ≤ g ∧ g ≤ 0) := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · right
    have : g ≤ 0 := by
      by_contra hg; push Not at hg
      have := mul_neg_of_pos_of_neg hg hx; omega
    rcases abs_cases g with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases x with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
  · subst hx; simp at h2; omega
  · left
    have : 0 ≤ g := by
      by_contra hg; push Not at hg
      have := mul_neg_of_neg_of_pos hg hx; omega
    rcases abs_cases g with ⟨a, _⟩ | ⟨a, _⟩ <;> rcases abs_cases x with ⟨b, _⟩ | ⟨b, _⟩ <;> omega
section fam
variable {ι : Type} [Fintype ι]
theorem fam_nonneg (a : ι → ℤ) (Y : ℤ) (hc : ∀ i, 0 ≤ a i * Y ∧ |a i| ≤ |Y|) (hY : 0 ≤ Y) :
    ∀ i, 0 ≤ a i := by
  intro i
  rcases conf_between (a i) Y (hc i).1 (hc i).2 with h | h <;> omega
theorem fam_nonpos (a : ι → ℤ) (Y : ℤ) (hc : ∀ i, 0 ≤ a i * Y ∧ |a i| ≤ |Y|) (hY : Y ≤ 0) :
    ∀ i, a i ≤ 0 := by
  intro i
  rcases conf_between (a i) Y (hc i).1 (hc i).2 with h | h <;> omega
theorem fam_abs_sum (a : ι → ℤ) (Y : ℤ) (hc : ∀ i, 0 ≤ a i * Y ∧ |a i| ≤ |Y|)
    (hs : ∑ i, a i = Y) : ∑ i, |a i| = |Y| := by
  rcases le_total 0 Y with hY | hY
  · have h := fam_nonneg a Y hc hY
    rw [abs_of_nonneg hY, ← hs]
    exact Finset.sum_congr rfl (fun i _ => abs_of_nonneg (h i))
  · have h := fam_nonpos a Y hc hY
    rw [abs_of_nonpos hY, ← hs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun i _ => abs_of_nonpos (h i))
theorem fam_partial (a : ι → ℤ) (Y : ℤ) (hc : ∀ i, 0 ≤ a i * Y ∧ |a i| ≤ |Y|)
    (hs : ∑ i, a i = Y) (S : Finset ι) :
    (0 ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ Y) ∨ (Y ≤ ∑ i ∈ S, a i ∧ ∑ i ∈ S, a i ≤ 0) := by
  rcases le_total 0 Y with hY | hY
  · have h := fam_nonneg a Y hc hY
    left
    refine ⟨Finset.sum_nonneg (fun i _ => h i), ?_⟩
    rw [← hs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun i _ _ => h i)
  · have h := fam_nonpos a Y hc hY
    right
    refine ⟨?_, Finset.sum_nonpos (fun i _ => h i)⟩
    rw [← hs]
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (f := fun i => -a i) (fun i _ _ => by have := h i; linarith)
    simp only [Finset.sum_neg_distrib] at this
    linarith
end fam
theorem list_to_fam {V : Type} [AddCommMonoid V] (P : V → Prop) (gs : List V) (y : V)
    (h1 : ∀ g ∈ gs, P g) (h2 : gs.sum = y) :
    ∃ (L : ℕ) (q : Fin L → V), (∀ i, P (q i)) ∧ ∑ i, q i = y := by
  refine ⟨gs.length, gs.get, fun i => h1 _ (List.get_mem gs i), ?_⟩
  rw [← h2, ← List.sum_ofFn, List.ofFn_get]
end IDPDilation.L16Aux
end
section
open Matrix
namespace IDPDilation.L16Aux
def aug {ρ' τ : Type} {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ) : Matrix (Fin d ⊕ ρ') (τ ⊕ Fin d) ℤ :=
  Matrix.fromCols A (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix ρ' (Fin d) ℤ))
theorem aug_mulVec {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ)
    (v : τ ⊕ Fin d → ℤ) :
    aug A *ᵥ v = A *ᵥ (fun t => v (Sum.inl t)) + Sum.elim (fun j => v (Sum.inr j)) 0 := by
  simp only [aug, fromCols_mulVec, fromRows_mulVec, one_mulVec, zero_mulVec]
  rfl
theorem claim {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ) (G : ℕ)
    (hG : ∀ y : τ ⊕ Fin d → ℤ, aug A *ᵥ y = 0 → ∃ gs : List (τ ⊕ Fin d → ℤ),
      (∀ g ∈ gs, aug A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧
        gs.sum = y)
    (M : ℕ) (hM : 1 ≤ M) (y : τ → ℤ) (z : Fin d → ℤ) (hy : A *ᵥ y = (M : ℤ) • Sum.elim z 0)
    (j0 : Fin d) (hz : (((2 * G + 1) ^ d * G : ℕ) : ℤ) < |z j0|) :
    ∃ (s : τ → ℤ) (p : Fin d → ℤ), A *ᵥ s = (M : ℤ) • Sum.elim p 0 ∧
      (∀ j, (0 ≤ p j ∧ p j ≤ z j) ∨ (z j ≤ p j ∧ p j ≤ 0)) ∧ 0 < |p j0| ∧ |p j0| ≤ G ∧
      (∀ t, (0 ≤ s t ∧ s t ≤ y t) ∨ (y t ≤ s t ∧ s t ≤ 0)) := by
  classical
  set Y : τ ⊕ Fin d → ℤ := Sum.elim y (-(M : ℤ) • z) with hYdef
  have hY : aug A *ᵥ Y = 0 := by
    rw [aug_mulVec]
    have h1 : (fun t => Y (Sum.inl t)) = y := rfl
    rw [h1, hy]
    ext (i | i) <;> simp [Y]
  obtain ⟨gs, h1, h2⟩ := hG Y hY
  obtain ⟨L, q, hq, hqs⟩ := list_to_fam _ gs Y h1 h2
  have hcoord : ∀ c, ∑ i, q i c = Y c := fun c => by rw [← hqs, Finset.sum_apply]
  have hconf : ∀ c i, 0 ≤ q i c * Y c ∧ |q i c| ≤ |Y c| := fun c i => (hq i).2.1 c
  set w : Fin L → Fin d → ℤ := fun i j => q i (Sum.inr j) with hwdef
  have hker : ∀ i, A *ᵥ (fun t => q i (Sum.inl t)) = - Sum.elim (w i) 0 := by
    intro i
    have := (hq i).1
    rw [aug_mulVec] at this
    exact eq_neg_of_add_eq_zero_left this
  set F : Finset (Fin d → ℤ) := Fintype.piFinset (fun _ => Finset.Icc (-(G : ℤ)) G) with hFdef
  have hwF : ∀ i, w i ∈ F := by
    intro i
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    exact abs_le.mp ((hq i).2.2 _)
  have hcardF : F.card = (2 * G + 1) ^ d := by
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    congr 1
    omega
  have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
  have habs : ∑ i, |w i j0| = (M : ℤ) * |z j0| := by
    have := fam_abs_sum (fun i => q i (Sum.inr j0)) (Y (Sum.inr j0)) (fun i => hconf _ i)
      (hcoord _)
    rw [this]
    simp only [Y, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, abs_mul, abs_neg,
      abs_of_pos hMpos]
  obtain ⟨g, hgF, hg0, hgM⟩ : ∃ g ∈ F, g j0 ≠ 0 ∧
      M ≤ (Finset.univ.filter (fun i => w i = g)).card := by
    by_contra hno
    push Not at hno
    have hfib : ∑ g ∈ F, ∑ i ∈ Finset.univ.filter (fun i => w i = g), |w i j0| =
        ∑ i, |w i j0| :=
      Finset.sum_fiberwise_of_maps_to (fun i _ => hwF i) _
    have hle : ∀ g ∈ F, ∑ i ∈ Finset.univ.filter (fun i => w i = g), |w i j0| ≤
        ((M : ℤ) - 1) * G := by
      intro g hg
      have e : ∑ i ∈ Finset.univ.filter (fun i => w i = g), |w i j0| =
          ((Finset.univ.filter (fun i => w i = g)).card : ℤ) * |g j0| := by
        rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.1 hi).2])]
        simp
      rw [e]
      by_cases h0 : g j0 = 0
      · rw [h0]; simp only [abs_zero, mul_zero]
        have : (0 : ℤ) ≤ (M : ℤ) - 1 := by linarith
        positivity
      · have hc := hno g hg h0
        have hgG : |g j0| ≤ G := by
          have := (Fintype.mem_piFinset.1 hg) j0
          rw [Finset.mem_Icc] at this
          exact abs_le.mpr this
        have hc' : (((Finset.univ.filter (fun i => w i = g)).card : ℕ) : ℤ) ≤ (M : ℤ) - 1 := by
          omega
        exact mul_le_mul hc' hgG (abs_nonneg _) (by linarith)
    have htot : (M : ℤ) * |z j0| ≤ (F.card : ℤ) * (((M : ℤ) - 1) * G) := by
      rw [← habs, ← hfib]
      calc ∑ g ∈ F, ∑ i ∈ Finset.univ.filter (fun i => w i = g), |w i j0|
          ≤ ∑ g ∈ F, ((M : ℤ) - 1) * G := Finset.sum_le_sum hle
        _ = (F.card : ℤ) * (((M : ℤ) - 1) * G) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    rw [hcardF] at htot
    push_cast at hz htot
    set K : ℤ := (2 * (G : ℤ) + 1) ^ d with hK
    have hK0 : 0 ≤ K := by positivity
    have hG0 : (0 : ℤ) ≤ G := by positivity
    have h3 : (M : ℤ) * (K * G + 1) ≤ (M : ℤ) * |z j0| :=
      mul_le_mul_of_nonneg_left (by linarith) hMpos.le
    nlinarith [mul_nonneg hK0 hG0]
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hgM
  have hSw : ∀ i ∈ S, w i = g := fun i hi => (Finset.mem_filter.1 (hSsub hi)).2
  refine ⟨fun t => ∑ i ∈ S, q i (Sum.inl t), -g, ?_, ?_, ?_, ?_, ?_⟩
  · have e1 : (fun t => ∑ i ∈ S, q i (Sum.inl t)) = ∑ i ∈ S, (fun t => q i (Sum.inl t)) := by
      ext t; simp [Finset.sum_apply]
    rw [e1, Matrix.mulVec_sum, Finset.sum_congr rfl (fun i _ => hker i),
      Finset.sum_congr rfl (fun i hi => by rw [hSw i hi]), Finset.sum_const, hScard]
    ext (j | j) <;> simp
  · intro j
    have hp := fam_partial (fun i => q i (Sum.inr j)) (Y (Sum.inr j)) (fun i => hconf _ i)
      (hcoord _) S
    have hsum : ∑ i ∈ S, q i (Sum.inr j) = (M : ℤ) * g j := by
      rw [Finset.sum_congr rfl (fun i hi => show q i (Sum.inr j) = g j from
        congrFun (hSw i hi) j)]
      simp [hScard]
    rw [hsum] at hp
    simp only [Y, Sum.elim_inr, Pi.smul_apply, smul_eq_mul] at hp
    simp only [Pi.neg_apply]
    rcases hp with ⟨a, b⟩ | ⟨a, b⟩
    · right
      constructor
      · nlinarith
      · nlinarith
    · left
      constructor
      · nlinarith
      · nlinarith
  · simp only [Pi.neg_apply, abs_neg]
    exact abs_pos.mpr hg0
  · simp only [Pi.neg_apply, abs_neg]
    have := (Fintype.mem_piFinset.1 hgF) j0
    rw [Finset.mem_Icc] at this
    exact abs_le.mpr this
  · intro t
    have hp := fam_partial (fun i => q i (Sum.inl t)) (Y (Sum.inl t)) (fun i => hconf _ i)
      (hcoord _) S
    simpa [Y] using hp
end IDPDilation.L16Aux
end
section
open Matrix
namespace IDPDilation.L16Aux
theorem elim_add {ρ' : Type} {d : ℕ} (a b : Fin d → ℤ) :
    (Sum.elim (a + b) 0 : Fin d ⊕ ρ' → ℤ) = Sum.elim a 0 + Sum.elim b 0 := by
  ext (j | j) <;> simp
theorem elim_sub {ρ' : Type} {d : ℕ} (a b : Fin d → ℤ) :
    (Sum.elim (a - b) 0 : Fin d ⊕ ρ' → ℤ) = Sum.elim a 0 - Sum.elim b 0 := by
  ext (j | j) <;> simp
theorem main_aux {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ) (G : ℕ)
    (hG : ∀ y : τ ⊕ Fin d → ℤ, aug A *ᵥ y = 0 → ∃ gs : List (τ ⊕ Fin d → ℤ),
      (∀ g ∈ gs, aug A *ᵥ g = 0 ∧ (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧
        gs.sum = y)
    (M : ℕ) (hM : 1 ≤ M) (r : Fin d ⊕ ρ' → ℤ) (k : ℕ) :
    ∀ (n : ℕ) (xs : Fin k → τ → ℤ) (zs : Fin k → Fin d → ℤ),
      (∑ i, ∑ j, |zs i j|).toNat = n → ∑ i, zs i = 0 →
      (∀ i, A *ᵥ xs i = r + (M : ℤ) • Sum.elim (zs i) 0) →
      ∃ (xs' : Fin k → τ → ℤ) (zs' : Fin k → Fin d → ℤ),
        (∀ i, A *ᵥ xs' i = r + (M : ℤ) • Sum.elim (zs' i) 0) ∧
        ∑ i, zs' i = 0 ∧ (∀ i j, |zs' i j| ≤ (((2 * G + 1) ^ d * G : ℕ) : ℤ)) ∧
        ∑ i, xs' i = ∑ i, xs i ∧
        (∀ t (lo hi : ℤ), (∀ i, lo ≤ xs i t ∧ xs i t ≤ hi) → ∀ i, lo ≤ xs' i t ∧ xs' i t ≤ hi) := by
  classical
  set B : ℤ := (((2 * G + 1) ^ d * G : ℕ) : ℤ) with hBdef
  have hB0 : 0 ≤ B := by positivity
  have hGB : (G : ℤ) ≤ B := by
    have : G ≤ (2 * G + 1) ^ d * G := Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
    rw [hBdef]; exact_mod_cast this
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro xs zs hn hz hA
  by_cases hgood : ∀ i j, |zs i j| ≤ B
  · exact ⟨xs, zs, hA, hz, hgood, rfl, fun t lo hi h i => h i⟩
  push Not at hgood
  obtain ⟨i0, j0, hbad⟩ := hgood
  have hsumj : ∑ i, zs i j0 = 0 := by
    have := congrFun hz j0
    rw [Finset.sum_apply] at this
    simpa using this
  obtain ⟨iA, iB, h1, h2, hgap⟩ : ∃ iA iB, zs iA j0 < 0 ∧ 0 < zs iB j0 ∧
      B < zs iB j0 - zs iA j0 := by
    rcases abs_cases (zs i0 j0) with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hpos : B < zs i0 j0 := by rw [ha] at hbad; exact hbad
      obtain ⟨i1, hi1⟩ : ∃ i1, zs i1 j0 < 0 := by
        by_contra hc'
        push Not at hc'
        have : (0 : ℤ) < ∑ i, zs i j0 :=
          Finset.sum_pos' (fun i _ => hc' i) ⟨i0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨i1, i0, hi1, by linarith, by linarith⟩
    · have hneg : zs i0 j0 < -B := by rw [ha] at hbad; linarith
      obtain ⟨i2, hi2⟩ : ∃ i2, 0 < zs i2 j0 := by
        by_contra hc'
        push Not at hc'
        have : ∑ i, zs i j0 < 0 :=
          Finset.sum_neg' (fun i _ => hc' i) ⟨i0, Finset.mem_univ _, by linarith⟩
        omega
      exact ⟨i0, i2, by linarith, hi2, by linarith⟩
  have hAB : iA ≠ iB := by intro h; subst h; linarith
  set y : τ → ℤ := xs iB - xs iA with hydef
  set z : Fin d → ℤ := zs iB - zs iA with hzdef
  have hy : A *ᵥ y = (M : ℤ) • Sum.elim z 0 := by
    rw [hydef, Matrix.mulVec_sub, hA, hA, hzdef, elim_sub, smul_sub]
    abel
  have hzj : B < |z j0| := by
    have : z j0 = zs iB j0 - zs iA j0 := rfl
    rw [abs_of_pos (by rw [this]; linarith), this]; exact hgap
  obtain ⟨s, p, hs, hpconf, hp0, hpG, hsy⟩ := claim A G hG M hM y z hy j0 hzj
  have hzj0 : z j0 = zs iB j0 - zs iA j0 := rfl
  have hpj0 : 0 < p j0 := by
    rcases hpconf j0 with ⟨a, b⟩ | ⟨a, b⟩
    · rcases abs_cases (p j0) with ⟨c, _⟩ | ⟨c, _⟩ <;> omega
    · omega
  have hpj0' : p j0 < z j0 := by
    have : p j0 ≤ |p j0| := le_abs_self _
    omega
  set xs' : Fin k → τ → ℤ := fun i => xs i + (if i = iA then s else 0) - (if i = iB then s else 0)
    with hxs'
  set zs' : Fin k → Fin d → ℤ :=
    fun i => zs i + (if i = iA then p else 0) - (if i = iB then p else 0) with hzs'
  have hxA : xs' iA = xs iA + s := by simp [hxs', hAB]
  have hxB : xs' iB = xs iB - s := by simp [hxs', hAB.symm]
  have hxo : ∀ i, i ≠ iA → i ≠ iB → xs' i = xs i := by intro i h1 h2; simp [hxs', h1, h2]
  have hzA : zs' iA = zs iA + p := by simp [hzs', hAB]
  have hzB : zs' iB = zs iB - p := by simp [hzs', hAB.symm]
  have hzo : ∀ i, i ≠ iA → i ≠ iB → zs' i = zs i := by intro i h1 h2; simp [hzs', h1, h2]
  have hA' : ∀ i, A *ᵥ xs' i = r + (M : ℤ) • Sum.elim (zs' i) 0 := by
    intro i
    by_cases hia : i = iA
    · subst hia
      rw [hxA, hzA, Matrix.mulVec_add, hA, hs, elim_add, smul_add]; abel
    · by_cases hib : i = iB
      · subst hib
        rw [hxB, hzB, Matrix.mulVec_sub, hA, hs, elim_sub, smul_sub]; abel
      · rw [hxo i hia hib, hzo i hia hib, hA]
  have hz' : ∑ i, zs' i = 0 := by
    simp only [hzs', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, hz]
    abel
  have hxsum : ∑ i, xs' i = ∑ i, xs i := by
    simp only [hxs', Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ, if_true]
    abel
  set φ : (Fin k → Fin d → ℤ) → Fin k → ℤ := fun w i => ∑ j, |w i j| with hφ
  have hpair : φ zs' iA + φ zs' iB < φ zs iA + φ zs iB := by
    simp only [hφ, ← Finset.sum_add_distrib]
    apply Finset.sum_lt_sum
    · intro j _
      rw [hzA, hzB]
      simp only [Pi.add_apply, Pi.sub_apply]
      exact abs_pair_le (zs iA j) (zs iB j) (p j) (hpconf j)
    · refine ⟨j0, Finset.mem_univ _, ?_⟩
      rw [hzA, hzB]
      simp only [Pi.add_apply, Pi.sub_apply]
      exact abs_pair_lt (zs iA j0) (zs iB j0) (p j0) h1 h2 hpj0 (by rw [← hzj0]; exact hpj0')
  have hdiff : ∑ i, (φ zs' i - φ zs i) = (φ zs' iA - φ zs iA) + (φ zs' iB - φ zs iB) := by
    apply Fintype.sum_eq_add iA iB hAB
    intro i ⟨h1, h2⟩
    show (∑ j, |zs' i j|) - ∑ j, |zs i j| = 0
    rw [hzo i h1 h2]; ring
  have hlt : ∑ i, φ zs' i < ∑ i, φ zs i := by
    have : ∑ i, φ zs' i - ∑ i, φ zs i < 0 := by
      rw [← Finset.sum_sub_distrib, hdiff]; linarith
    linarith
  have hnn : 0 ≤ ∑ i, φ zs' i := by
    apply Finset.sum_nonneg; intro i _; apply Finset.sum_nonneg; intro j _; exact abs_nonneg _
  have hlt' : (∑ i, ∑ j, |zs' i j|).toNat < n := by
    rw [← hn]
    have hh : ∑ i, φ zs' i = ∑ i, ∑ j, |zs' i j| := rfl
    have hh2 : ∑ i, φ zs i = ∑ i, ∑ j, |zs i j| := rfl
    rw [← hh, ← hh2]
    omega
  obtain ⟨xs'', zs'', h1'', h2'', h3'', h4'', h5''⟩ := ih _ hlt' xs' zs' rfl hz' hA'
  refine ⟨xs'', zs'', h1'', h2'', h3'', by rw [h4'', hxsum], ?_⟩
  intro t lo hi hlo
  apply h5'' t lo hi
  intro i
  by_cases hia : i = iA
  · subst hia
    rw [hxA]
    have hA1 := hlo i
    have hB1 := hlo iB
    simp only [Pi.add_apply]
    rcases hsy t with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [hydef, Pi.sub_apply] at a b <;>
      constructor <;> linarith
  · by_cases hib : i = iB
    · subst hib
      rw [hxB]
      have hA1 := hlo iA
      have hB1 := hlo i
      simp only [Pi.sub_apply]
      rcases hsy t with ⟨a, b⟩ | ⟨a, b⟩ <;> simp only [hydef, Pi.sub_apply] at a b <;>
        constructor <;> linarith
    · rw [hxo i hia hib]; exact hlo i
end IDPDilation.L16Aux
end
open Matrix in
theorem solution {ρ' τ : Type} [Fintype τ] {d : ℕ} (A : Matrix (Fin d ⊕ ρ') τ ℤ)
    (G : ℕ)
    (hG : ∀ y : τ ⊕ Fin d → ℤ,
      Matrix.fromCols A (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix ρ' (Fin d) ℤ))
        *ᵥ y = 0 →
      ∃ gs : List (τ ⊕ Fin d → ℤ),
        (∀ g ∈ gs, Matrix.fromCols A
            (Matrix.fromRows (1 : Matrix (Fin d) (Fin d) ℤ) (0 : Matrix ρ' (Fin d) ℤ)) *ᵥ g = 0 ∧
          (∀ j, 0 ≤ g j * y j ∧ |g j| ≤ |y j|) ∧ ∀ j, |g j| ≤ (G : ℤ)) ∧ gs.sum = y)
    (M : ℕ) (hM : 1 ≤ M) (r' : Fin d ⊕ ρ' → ℤ) (xA xB : τ → ℤ) (z : Fin d → ℤ)
    (hA : A *ᵥ xA = r') (hB : A *ᵥ xB = r' + (M : ℤ) • Sum.elim z 0)
    (j0 : Fin d) (hz : (((2 * G + 1) ^ d * G : ℕ) : ℤ) < |z j0|) :
    ∃ (xA' xB' : τ → ℤ) (p : Fin d → ℤ),
      (∀ j, (0 ≤ p j ∧ p j ≤ z j) ∨ (z j ≤ p j ∧ p j ≤ 0)) ∧ 0 < |p j0| ∧ |p j0| < |z j0| ∧
      A *ᵥ xA' = r' + (M : ℤ) • Sum.elim p 0 ∧ A *ᵥ xB' = r' + (M : ℤ) • Sum.elim (z - p) 0 ∧
      xA' + xB' = xA + xB ∧
      ∀ t, (min (xA t) (xB t) ≤ xA' t ∧ xA' t ≤ max (xA t) (xB t)) ∧
        (min (xA t) (xB t) ≤ xB' t ∧ xB' t ≤ max (xA t) (xB t)) := by
  have hy : A *ᵥ (xB - xA) = (M : ℤ) • Sum.elim z 0 := by
    rw [Matrix.mulVec_sub, hA, hB]; abel
  obtain ⟨s, p, hs, hp, hp0, hpG, hst⟩ :=
    IDPDilation.L16Aux.claim A G (fun y hy => hG y hy) M hM (xB - xA) z hy j0 hz
  have hGle : (G : ℤ) ≤ (((2 * G + 1) ^ d * G : ℕ) : ℤ) := by
    have : G ≤ (2 * G + 1) ^ d * G := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
    exact_mod_cast this
  refine ⟨xA + s, xB - s, p, hp, hp0, by linarith, ?_, ?_, by abel, fun t => ?_⟩
  · rw [Matrix.mulVec_add, hA, hs]
  · rw [Matrix.mulVec_sub, hB, hs]
    ext i
    rcases i with i | i <;> simp [mul_sub] <;> ring
  · have := hst t
    simp only [Pi.sub_apply, Pi.add_apply] at this ⊢
    constructor <;> constructor <;>
      rcases this with h | h <;> simp only [min_le_iff, le_max_iff] <;> omega
