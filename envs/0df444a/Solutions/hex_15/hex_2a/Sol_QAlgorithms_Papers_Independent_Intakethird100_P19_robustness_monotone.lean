-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakethird100.P19.robustness_monotone
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:01.56107+00:00
-- url     : https://prove2.me/submissions/6d11eb2b-baa1-4503-91d9-abe47a547eff

import Definitions.hex_79.hex_1e.Def_QAlgorithms_Papers_Independent_Intakethird100_P19

noncomputable section

open QAlgorithms QAlgorithms.Entanglement
open QAlgorithms.Papers.Independent.Intakethird100.P19
open QAlgorithms.Papers.Independent.Information100.P21 (Op)
open QAlgorithms.Papers.Independent.Information100.P19 (Bip)
open scoped Matrix ComplexOrder ComplexConjugate Kronecker

attribute [local instance] Classical.propDecidable Classical.decEq

variable {A B : Type} [Fintype A] [Fintype B]

-- Nonzero positive matrices can be normalized, so the positive span theorem
-- also gives a spanning set consisting only of density matrices.
open scoped MatrixOrder in
private lemma density_span (X : Op A) :
    X ∈ Submodule.span ℂ {D : Op A | IsDensityMatrix D} := by
  have h : Submodule.span ℂ {D : Op A | 0 ≤ D} ≤
      Submodule.span ℂ {D : Op A | IsDensityMatrix D} := by
    apply Submodule.span_le.mpr
    intro D hD
    change D ∈ Submodule.span ℂ {Y : Op A | IsDensityMatrix Y}
    have hp := Matrix.nonneg_iff_posSemidef.mp hD
    by_cases ht : D.trace = 0
    · rw [hp.trace_eq_zero_iff.mp ht]
      exact Submodule.zero_mem _
    have hn : 0 ≤ D.trace⁻¹ := by
      have hr := Complex.eq_re_of_ofReal_le (r := 0) (z := D.trace)
        (by simpa only [Complex.ofReal_zero] using hp.trace_nonneg)
      rw [hr, ← Complex.ofReal_inv, Complex.zero_le_real]
      exact inv_nonneg.mpr (Complex.nonneg_iff.mp hp.trace_nonneg).1
    have hd : IsDensityMatrix (D.trace⁻¹ • D) :=
      ⟨hp.smul hn, by rw [Matrix.trace_smul, smul_eq_mul, inv_mul_cancel₀ ht]⟩
    have hm : D.trace⁻¹ • D ∈ Submodule.span ℂ {Y : Op A | IsDensityMatrix Y} :=
      Submodule.subset_span hd
    simpa only [smul_smul, mul_inv_cancel₀ ht, one_smul] using
      Submodule.smul_mem _ D.trace hm
  apply h
  rw [CStarAlgebra.span_nonneg]
  exact Submodule.mem_top

private abbrev Factors (I J : Type) [Fintype I] [Fintype J] :=
  {X : Op I // IsDensityMatrix X} × {Y : Op J // IsDensityMatrix Y}

private def productOp (P : Factors A B) : Op (A × B) := P.1.val ⊗ₖ P.2.val

private lemma product_density (P : Factors A B) : IsDensityMatrix (productOp P) := by
  refine ⟨P.1.property.1.kronecker P.2.property.1, ?_⟩
  rw [productOp, Matrix.trace_kronecker, P.1.property.2, P.2.property.2, mul_one]

private lemma product_span (X : Op (A × B)) :
    X ∈ Submodule.span ℂ (Set.range (productOp (A := A) (B := B))) := by
  let S := Submodule.span ℂ (Set.range (productOp (A := A) (B := B)))
  have tensor (U : Op A) (V : Op B) : U ⊗ₖ V ∈ S := by
    refine Submodule.span_induction₂ (p := fun U V _ _ => U ⊗ₖ V ∈ S)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ (density_span U) (density_span V)
    · intro x y hx hy
      exact Submodule.subset_span ⟨(⟨x, hx⟩, ⟨y, hy⟩), rfl⟩
    · intro y _
      rw [Matrix.zero_kronecker]
      exact S.zero_mem
    · intro x _
      rw [Matrix.kronecker_zero]
      exact S.zero_mem
    · intro x y z _ _ _ hx hy
      rw [Matrix.add_kronecker]
      exact S.add_mem hx hy
    · intro x y z _ _ _ hy hz
      rw [Matrix.kronecker_add]
      exact S.add_mem hy hz
    · intro r x y _ _ h
      rw [Matrix.smul_kronecker]
      exact S.smul_mem r h
    · intro r x y _ _ h
      rw [Matrix.kronecker_smul]
      exact S.smul_mem r h
  refine Matrix.induction_on' X S.zero_mem (fun _ _ => S.add_mem) ?_
  rintro ⟨i, k⟩ ⟨j, l⟩ z
  simpa only [Matrix.single_kronecker_single, mul_one] using
    tensor (Matrix.single i j z) (Matrix.single k l 1)

-- Taking the Hermitian part replaces the complex coefficients by their real parts.
private lemma real_expansion (X : Op (A × B)) (hX : X.IsHermitian) :
    ∃ (n : ℕ) (P : Fin n → Factors A B) (w : Fin n → ℝ),
      (∑ i, (w i : ℂ) • productOp (P i)) = X := by
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (product_span X)
  let n := Fintype.card c.support
  let e : Fin n ≃ ↥c.support := (Fintype.equivFin _).symm
  let P (i : Fin n) : Factors A B := (e i).val
  have hexp : (∑ i, c (P i) • productOp (P i)) = X := by
    rw [← hc, Finsupp.sum, ← Finset.sum_coe_sort c.support]
    exact e.sum_comp (fun p => c p.val • productOp p.val)
  refine ⟨n, P, fun i => (c (P i)).re, ?_⟩
  apply (smul_right_inj (by norm_num : (2 : ℂ) ≠ 0)).mp
  calc
    _ = (∑ i, c (P i) • productOp (P i)) + (∑ i, c (P i) • productOp (P i))ᴴ := by
      rw [Finset.smul_sum, Matrix.conjTranspose_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.conjTranspose_smul, (product_density (P i)).1.isHermitian.eq,
        ← add_smul, Complex.star_def, Complex.add_conj, Complex.ofReal_mul,
        Complex.ofReal_ofNat, smul_smul]
    _ = _ := by rw [hexp, hX.eq, two_smul]

private lemma cone_sum {n : ℕ} (P : Fin n → Factors A B) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) :
    IsSeparablePositive (∑ i, (w i : ℂ) • productOp (P i)) :=
  ⟨n, w, fun i => (P i).1.val, fun i => (P i).2.val, hw,
    fun i => ⟨(P i).1.property, (P i).2.property⟩, rfl⟩

private lemma state_sum {n : ℕ} (P : Fin n → Factors A B) (w : Fin n → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    SeparableState (∑ i, (w i : ℂ) • productOp (P i)) := by
  refine ⟨⟨Matrix.posSemidef_sum _ (fun i _ =>
    (product_density (P i)).1.smul (Complex.zero_le_real.mpr (hw i))), ?_⟩, cone_sum P w hw⟩
  rw [Matrix.trace_sum]
  simp only [Matrix.trace_smul, smul_eq_mul, (product_density _).2, mul_one,
    ← Complex.ofReal_sum, hs, Complex.ofReal_one]

-- Add enough of each product term to make all coefficients nonnegative.
private lemma feasible (X : Op (A × B)) (hX : IsDensityMatrix X) :
    {s : ℝ | 0 ≤ s ∧ ∃ sigma : Op (A × B), SeparableState sigma ∧
      IsSeparablePositive (X + (s : ℂ) • sigma)}.Nonempty := by
  obtain ⟨n, P, w, hw⟩ := real_expansion X hX.1.isHermitian
  have hn : n ≠ 0 := by
    intro he
    subst n
    have htr := hX.2
    rw [← hw] at htr
    simp at htr
  let : NeZero n := ⟨hn⟩
  let u (i : Fin n) := |w i| + 1
  let s := ∑ i, u i
  have hu (i) : 0 < u i := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  have hs : 0 < s := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  let p (i : Fin n) := u i / s
  have hp : ∑ i, p i = 1 := by
    rw [show (∑ i, p i) = s / s from (Finset.sum_div _ _ _).symm, div_self hs.ne']
  refine ⟨s, hs.le, _, state_sum P p (fun i => div_nonneg (hu i).le hs.le) hp, ?_⟩
  have hmix : X + (s : ℂ) • (∑ i, (p i : ℂ) • productOp (P i)) =
      ∑ i, ((w i + u i : ℝ) : ℂ) • productOp (P i) := by
    rw [← hw, Finset.smul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul, ← Complex.ofReal_mul, show s * p i = u i from
      mul_div_cancel₀ _ hs.ne', ← add_smul, Complex.ofReal_add (w i) (u i)]
  rw [hmix]
  apply cone_sum
  intro i
  exact neg_le_iff_add_nonneg'.mp ((neg_le_abs (w i)).trans (le_add_of_nonneg_right zero_le_one))

private lemma channel_density [DecidableEq A] {L : Superop A B} (hL : IsChannel L)
    {X : Op A} (hX : IsDensityMatrix X) : IsDensityMatrix (L X) := by
  obtain ⟨m, E, hE, h⟩ := hL
  unfold IsKrausFamily at hE
  rw [h, krausApply]
  refine ⟨Matrix.posSemidef_sum _ (fun i _ => hX.1.mul_mul_conjTranspose_same (E i)), ?_⟩
  rw [Matrix.trace_sum]
  calc
    _ = ∑ i, ((E i)ᴴ * E i * X).trace :=
      Finset.sum_congr rfl (fun i _ => Matrix.trace_mul_cycle (E i) X (E i)ᴴ)
    _ = 1 := by rw [← Matrix.trace_sum, ← Matrix.sum_mul, hE, Matrix.one_mul, hX.2]

private lemma channel_mix [DecidableEq A] {L : Superop A B} (hL : IsChannel L)
    (X Y : Op A) (t : ℂ) : L (X + t • Y) = L X + t • L Y := by
  obtain ⟨m, E, _, h⟩ := hL
  simp only [h, krausApply, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Finset.sum_add_distrib, Finset.smul_sum]

theorem solution {a b c d : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (rho : Bip a b) (hrho : IsDensityMatrix rho)
    (L : Superop (Fin a × Fin b) (Fin c × Fin d)) (hL : IsChannel L) (hne : NE L) :
    standardStateRobustness (L rho) ≤ standardStateRobustness rho := by
  clear ha hb hc hd
  unfold standardStateRobustness
  refine csInf_le_csInf ⟨0, fun _ hs => hs.1⟩ (feasible rho hrho) ?_
  rintro s ⟨hs, sigma, hσ, hmix⟩
  refine ⟨hs, L sigma, ⟨channel_density hL hσ.1, hne.2 _ hσ.2⟩, ?_⟩
  rw [← channel_mix hL]
  exact hne.2 _ hmix

end
