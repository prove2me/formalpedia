-- Prove2me | solution 1 for MindUploadingTheory.MUT_sharp_task_broadcast_criterion
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-13T09:19:56.914237+00:00
-- url     : https://prove2.me/submissions/4cc769c3-4ba1-4e45-9e2c-42db117b9815

import Definitions.hex_e2.hex_3d.Def_MUT_TaskBroadcasting
import Mathlib.Tactic
open scoped BigOperators Matrix ComplexOrder
open MindUploadingTheory

namespace P2MBC

section partition
variable {I Q : Type} [Fintype I] [DecidableEq I]

/-- A common orthogonal refinement of commuting projections. -/
lemma exists_partition (P : Q → Matrix I I ℂ)
    (hH : ∀ q, (P q)ᴴ = P q) (hI : ∀ q, P q * P q = P q)
    (hC : ∀ q r, P q * P r = P r * P q) (s : Finset Q) :
    ∃ (A : Type) (_ : Fintype A) (_ : DecidableEq A) (E : A → Matrix I I ℂ),
      (∀ a, (E a)ᴴ = E a) ∧ (∀ a b, E a * E b = if a = b then E a else 0) ∧
      (∑ a, E a = 1) ∧ (∀ a q, E a * P q = P q * E a) ∧
      (∀ q ∈ s, ∃ S : Finset A, P q = ∑ a ∈ S, E a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, inferInstance, inferInstance, fun _ => 1, ?_, ?_, ?_, ?_, ?_⟩
    · intro a; simp
    · intro a b; simp [Subsingleton.elim a b]
    · simp
    · intro a q; simp
    · intro q hq; simp at hq
  | insert q0 s hq0 ih =>
    obtain ⟨A, fA, dA, E, hEH, hEE, hEs, hEP, hEs'⟩ := ih
    let f : Bool → Matrix I I ℂ := fun b => if b then P q0 else 1 - P q0
    have hfH : ∀ b, (f b)ᴴ = f b := by
      intro b; cases b <;> simp [f, Matrix.conjTranspose_sub, hH]
    have hfP : ∀ b q, f b * P q = P q * f b := by
      intro b q; cases b
      · simp [f, sub_mul, mul_sub, hC q0 q]
      · simp [f, hC q0 q]
    have hfE : ∀ b a, E a * f b = f b * E a := by
      intro b a; cases b
      · simp [f, mul_sub, sub_mul, hEP a q0]
      · simp [f, hEP a q0]
    have hff : ∀ b b', f b * f b' = if b = b' then f b else 0 := by
      intro b b'; cases b <;> cases b' <;> simp [f, mul_sub, sub_mul, hI q0]
    have hsumf : ∑ b, f b = 1 := by
      simp [f]
    refine ⟨A × Bool, inferInstance, inferInstance, fun x => E x.1 * f x.2, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [Matrix.conjTranspose_mul, hfH, hEH, ← hfE]
    · intro x y
      have : E x.1 * f x.2 * (E y.1 * f y.2) = (E x.1 * E y.1) * (f x.2 * f y.2) := by
        calc E x.1 * f x.2 * (E y.1 * f y.2) = E x.1 * (f x.2 * E y.1) * f y.2 := by
              simp only [Matrix.mul_assoc]
          _ = E x.1 * (E y.1 * f x.2) * f y.2 := by rw [← hfE]
          _ = (E x.1 * E y.1) * (f x.2 * f y.2) := by simp only [Matrix.mul_assoc]
      rw [this, hEE, hff]
      obtain ⟨a, b⟩ := x
      obtain ⟨a', b'⟩ := y
      by_cases h1 : a = a' <;> by_cases h2 : b = b' <;> simp [h1, h2]
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, hsumf, Matrix.mul_one]
      exact hEs
    · intro x q
      rw [Matrix.mul_assoc, hfP, ← Matrix.mul_assoc, hEP, Matrix.mul_assoc]
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · refine ⟨Finset.univ.filter (fun x => x.2 = true), ?_⟩
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        simp only [Fintype.sum_bool, if_true, Bool.false_eq_true, if_false, add_zero]
        simp only [f, if_true]
        rw [← Finset.sum_mul, hEs, Matrix.one_mul]
      · obtain ⟨S, hS⟩ := hEs' q hqs
        refine ⟨S ×ˢ Finset.univ, ?_⟩
        rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, hsumf, Matrix.mul_one]
        exact hS
end partition


section kron
variable {I : Type} [Fintype I] [DecidableEq I]

def kronL (P : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun x y => P x.1 y.1 * (if x.2 = y.2 then 1 else 0)

def kronR (P : Matrix I I ℂ) : Matrix (I × I) (I × I) ℂ :=
  Matrix.of fun x y => (if x.1 = y.1 then 1 else 0) * P x.2 y.2

lemma kronL_mul (A B : Matrix I I ℂ) : kronL A * kronL B = kronL (A * B) := by
  ext x y
  simp only [kronL, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq, mul_assoc]

lemma kronL_conjTranspose (A : Matrix I I ℂ) : (kronL A)ᴴ = kronL Aᴴ := by
  ext x y
  simp only [kronL, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : x.2 = y.2 <;> simp [h, eq_comm]

lemma kronL_kronR_comm (A B : Matrix I I ℂ) : kronL A * kronR B = kronR B * kronL A := by
  ext x y
  simp only [kronL, kronR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  simp [Finset.sum_ite_eq]
  ring

lemma trace_trR (P : Matrix I I ℂ) (Y : Matrix (I × I) (I × I) ℂ) :
    (P * WildeQIT.partialTraceRight Y).trace = (kronL P * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, WildeQIT.partialTraceRight, kronL,
    Matrix.of_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp_rw [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  rw [Finset.sum_comm]
  simp [Finset.mul_sum]

lemma trace_trL (P : Matrix I I ℂ) (Y : Matrix (I × I) (I × I) ℂ) :
    (P * WildeQIT.partialTraceLeft Y).trace = (kronR P * Y).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, WildeQIT.partialTraceLeft, kronR,
    Matrix.of_apply, Fintype.sum_prod_type]
  conv_rhs => enter [2, x, 2, x1]; rw [Finset.sum_comm]
  simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  conv_lhs => enter [2, i]; rw [Finset.sum_comm]
  rw [Finset.sum_comm]

end kron


section herm
variable {I : Type} [Fintype I] [DecidableEq I]

lemma quad (X : Matrix I I ℂ) (a b : I) (c : ℂ) :
    (X * Matrix.vecMulVec (Pi.single a 1 + Pi.single b c : I → ℂ)
      (star (Pi.single a 1 + Pi.single b c : I → ℂ))).trace =
      X a a + c * X a b + star c * X b a + c * star c * X b b := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec]
  simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.star_apply, mul_add, add_mul,
    Finset.sum_add_distrib, Pi.single_apply]
  simp [Matrix.mulVec, dotProduct, Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Pi.single_apply, apply_ite (starRingEnd ℂ), mul_ite, ite_mul]
  ring

lemma vv_trace (a b : I) (hab : a ≠ b) (c : ℂ) :
    (Matrix.vecMulVec (Pi.single a 1 + Pi.single b c : I → ℂ)
      (star (Pi.single a 1 + Pi.single b c : I → ℂ))).trace = 1 + c * star c := by
  rw [Matrix.trace_vecMulVec]
  simp [dotProduct, Finset.sum_add_distrib, mul_add, add_mul, Finset.sum_ite_eq,
    Finset.sum_ite_eq', Pi.single_apply, apply_ite (starRingEnd ℂ), mul_ite, ite_mul, hab,
    hab.symm]

lemma herm_zero (X : Matrix I I ℂ) (hX : Xᴴ = X)
    (h : ∀ ρ : Matrix I I ℂ, WildeQIT.IsDensityOperator ρ → (X * ρ).trace.re = 0) : X = 0 := by
  have hdiag : ∀ a, X a a = 0 := by
    intro a
    have hρ : WildeQIT.IsDensityOperator (Matrix.diagonal (Pi.single a (1:ℂ))) := by
      refine ⟨?_, ?_⟩
      · rw [Matrix.posSemidef_diagonal_iff]
        intro i
        by_cases hi : i = a <;> simp [Pi.single_apply, hi]
      · simp [Matrix.trace_diagonal]
    have h1 := h _ hρ
    have e : (X * Matrix.diagonal (Pi.single a (1:ℂ))).trace = X a a := by
      simp [Matrix.trace, Matrix.mul_diagonal, Pi.single_apply]
    rw [e] at h1
    have him : (X a a).im = 0 := by
      have h2 := congrFun (congrFun hX a) a
      rw [Matrix.conjTranspose_apply] at h2
      exact Complex.conj_eq_iff_im.mp h2
    exact Complex.ext h1 him
  ext a b
  by_cases hab : a = b
  · subst hab; simpa using hdiag a
  · have hden : ∀ c : ℂ, c * star c = 1 → WildeQIT.IsDensityOperator
        ((1/2 : ℂ) • Matrix.vecMulVec (Pi.single a 1 + Pi.single b c : I → ℂ)
          (star (Pi.single a 1 + Pi.single b c : I → ℂ))) := by
      intro c hc
      refine ⟨(Matrix.posSemidef_vecMulVec_self_star _).smul
        (by rw [show (1/2 : ℂ) = ((1/2:ℝ):ℂ) by norm_num]; exact Complex.zero_le_real.mpr (by norm_num)), ?_⟩
      rw [Matrix.trace_smul, vv_trace a b hab, hc]
      norm_num
    have hba : X b a = star (X a b) := by
      have h2 := congrFun (congrFun hX a) b
      rw [Matrix.conjTranspose_apply] at h2
      rw [← h2]; simp
    have hre := h _ (hden 1 (by simp))
    have him := h _ (hden Complex.I (by simp [Complex.mul_conj]))
    rw [Matrix.mul_smul, Matrix.trace_smul, quad] at hre him
    simp only [hdiag, hba] at hre him
    simp [Complex.smul_re, Complex.mul_re] at hre him
    show X a b = 0
    apply Complex.ext
    · simp; linarith
    · simp; linarith

end herm


section forward
variable {I : Type} [Fintype I] [DecidableEq I]

lemma kronR_mul (A B : Matrix I I ℂ) : kronR A * kronR B = kronR (A * B) := by
  ext x y
  simp only [kronR, Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq, mul_assoc]

lemma kronR_conjTranspose (A : Matrix I I ℂ) : (kronR A)ᴴ = kronR Aᴴ := by
  ext x y
  simp only [kronR, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : x.1 = y.1 <;> simp [h, eq_comm]

lemma trace_apply_eq {J : Type} [Fintype J] [DecidableEq J] (C : WildeQIT.QChannel I J)
    (E : Matrix J J ℂ) (ρ : Matrix I I ℂ) :
    (E * C.apply ρ).trace = ((∑ m, (C.K m)ᴴ * E * C.K m) * ρ).trace := by
  unfold WildeQIT.QChannel.apply
  rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro m _
  have h1 : E * (C.K m * ρ * (C.K m)ᴴ) = (E * (C.K m * ρ)) * (C.K m)ᴴ := by
    simp [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm]
  simp [Matrix.mul_assoc]

lemma expect_apply (N : WildeQIT.QChannel I I) (M X : Matrix I I ℂ) :
    MUT_expectation M (N.apply X) = (MUT_pullback N M * X).trace.re := by
  unfold MUT_expectation MUT_pullback
  rw [trace_apply_eq]

lemma intertwine {J : Type} [Fintype J] [DecidableEq J] {ι : Type} [Fintype ι]
    (L : ι → Matrix J I ℂ) (hL : ∑ m, (L m)ᴴ * L m = 1)
    (E : Matrix J J ℂ) (hE : Eᴴ = E) (hEE : E * E = E)
    (P : Matrix I I ℂ) (hP : Pᴴ = P) (hPP : P * P = P)
    (hA : ∑ m, (L m)ᴴ * E * L m = P) : ∀ m, E * L m = L m * P := by
  have e : ∀ m, (E * L m - L m * P)ᴴ * (E * L m - L m * P) =
      (L m)ᴴ * E * L m - (L m)ᴴ * E * L m * P - P * ((L m)ᴴ * E * L m)
        + P * ((L m)ᴴ * L m) * P := by
    intro m
    have h1 : (L m)ᴴ * E * (E * L m) = (L m)ᴴ * E * L m := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc E E, hEE]; simp [Matrix.mul_assoc]
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hE, hP]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc] at h1 ⊢
    rw [h1]
    noncomm_ring
  have hsum : ∑ m, (E * L m - L m * P)ᴴ * (E * L m - L m * P) = 0 := by
    simp_rw [e]
    have h3 : ∑ x, P * ((L x)ᴴ * L x) * P = P * (∑ m, (L m)ᴴ * L m) * P := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, h3, hA, hL]
    simp [hPP]
  have htr : ∑ m, ((E * L m - L m * P)ᴴ * (E * L m - L m * P)).trace = 0 := by
    rw [← Matrix.trace_sum, hsum]; simp
  have hnn : ∀ m ∈ Finset.univ, 0 ≤ ((E * L m - L m * P)ᴴ * (E * L m - L m * P)).trace := by
    intro m _
    exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg
  have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htr
  intro m
  have := hz m (Finset.mem_univ m)
  rw [Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at this
  exact sub_eq_zero.mp this

lemma forward_aux (C : WildeQIT.QChannel I (I × I)) (P R : Matrix I I ℂ)
    (hPH : Pᴴ = P) (hPI : P * P = P) (hRH : Rᴴ = R) (hRI : R * R = R)
    (h1 : ∀ ρ : Matrix I I ℂ, WildeQIT.IsDensityOperator ρ →
      (P * WildeQIT.partialTraceRight (C.apply ρ)).trace.re = (P * ρ).trace.re)
    (h2 : ∀ ρ : Matrix I I ℂ, WildeQIT.IsDensityOperator ρ →
      (R * WildeQIT.partialTraceLeft (C.apply ρ)).trace.re = (R * ρ).trace.re) :
    P * R = R * P := by
  have hE1H : (kronL P)ᴴ = kronL P := by rw [kronL_conjTranspose, hPH]
  have hE1I : kronL P * kronL P = kronL P := by rw [kronL_mul, hPI]
  have hE2H : (kronR R)ᴴ = kronR R := by rw [kronR_conjTranspose, hRH]
  have hE2I : kronR R * kronR R = kronR R := by rw [kronR_mul, hRI]
  have hA : ∑ m, (C.K m)ᴴ * kronL P * C.K m = P := by
    have : (∑ m, (C.K m)ᴴ * kronL P * C.K m) - P = 0 := by
      apply herm_zero
      · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, hPH]
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hE1H, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      · intro ρ hρ
        rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, ← trace_apply_eq, ← trace_trR,
          h1 ρ hρ, sub_self]
    exact sub_eq_zero.mp this
  have hB : ∑ m, (C.K m)ᴴ * kronR R * C.K m = R := by
    have : (∑ m, (C.K m)ᴴ * kronR R * C.K m) - R = 0 := by
      apply herm_zero
      · rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sum, hRH]
        congr 1
        apply Finset.sum_congr rfl
        intro m _
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hE2H, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      · intro ρ hρ
        rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, ← trace_apply_eq, ← trace_trL,
          h2 ρ hρ, sub_self]
    exact sub_eq_zero.mp this
  have hint1 := intertwine C.K C.complete (kronL P) hE1H hE1I P hPH hPI hA
  have hint2 := intertwine C.K C.complete (kronR R) hE2H hE2I R hRH hRI hB
  have hcomm := kronL_kronR_comm P R
  calc P * R = (∑ m, (C.K m)ᴴ * kronL P * C.K m) * R := by rw [hA]
    _ = ∑ m, (C.K m)ᴴ * (kronL P * kronR R) * C.K m := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [Matrix.mul_assoc _ _ R, ← hint2 m]
      simp only [Matrix.mul_assoc]
    _ = ∑ m, (C.K m)ᴴ * (kronR R * kronL P) * C.K m := by rw [hcomm]
    _ = (∑ m, (C.K m)ᴴ * kronR R * C.K m) * P := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro m _
      rw [Matrix.mul_assoc _ _ P, ← hint1 m]
      simp only [Matrix.mul_assoc]
    _ = R * P := by rw [hB]

lemma forward {Q : Type} (N : Q → WildeQIT.QChannel I I) (M : Q → Matrix I I ℂ)
    (hSharp : ∀ q, (MUT_pullback (N q) (M q)).IsHermitian ∧
      MUT_pullback (N q) (M q) * MUT_pullback (N q) (M q) = MUT_pullback (N q) (M q))
    (C : WildeQIT.QChannel I (I × I)) (hC : MUT_broadcastsTasks N M C) :
    ∀ q r, MUT_pullback (N q) (M q) * MUT_pullback (N r) (M r) =
      MUT_pullback (N r) (M r) * MUT_pullback (N q) (M q) := by
  intro q r
  apply forward_aux C _ _ (hSharp q).1.eq (hSharp q).2 (hSharp r).1.eq (hSharp r).2
  · intro ρ hρ
    have := (hC ρ hρ q).1
    rw [expect_apply, expect_apply] at this
    exact this
  · intro ρ hρ
    have := (hC ρ hρ r).2
    rw [expect_apply, expect_apply] at this
    exact this

end forward


section build
variable {I : Type} [Fintype I] [DecidableEq I]

/-- tr E for a Hermitian idempotent is a nonnegative real. -/
lemma tr_proj (E : Matrix I I ℂ) (hH : Eᴴ = E) (hI : E * E = E) :
    E.trace = ((E.trace.re : ℝ) : ℂ) ∧ 0 ≤ E.trace.re := by
  have h0 : 0 ≤ (Eᴴ * E).trace := (Matrix.posSemidef_conjTranspose_mul_self E).trace_nonneg
  rw [hH, hI] at h0
  rw [Complex.nonneg_iff] at h0
  refine ⟨?_, h0.1⟩
  apply Complex.ext
  · simp
  · simp; exact h0.2.symm

lemma eq_zero_of_tr (E : Matrix I I ℂ) (hH : Eᴴ = E) (hI : E * E = E) (h : E.trace.re = 0) :
    E = 0 := by
  have h1 := (tr_proj E hH hI).1
  rw [h] at h1
  have : (Eᴴ * E).trace = 0 := by rw [hH, hI]; simpa using h1
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp this

/-- the normalisation constant `s = (tr E)^{-1/2}`. -/
noncomputable def sc (E : Matrix I I ℂ) : ℝ := Real.sqrt ((E.trace.re)⁻¹)

lemma sc_sq_mul (E : Matrix I I ℂ) (hH : Eᴴ = E) (hI : E * E = E) :
    (((sc E : ℝ) : ℂ) ^ 2 * E.trace) • E = E := by
  obtain ⟨h1, h2⟩ := tr_proj E hH hI
  by_cases h : E.trace.re = 0
  · simp [eq_zero_of_tr E hH hI h]
  · have hpos : 0 < E.trace.re := lt_of_le_of_ne h2 (Ne.symm h)
    have hsq : (sc E) ^ 2 = (E.trace.re)⁻¹ := by
      unfold sc; rw [Real.sq_sqrt (inv_nonneg.mpr h2)]
    have : ((sc E : ℝ) : ℂ) ^ 2 * E.trace = 1 := by
      rw [h1, ← Complex.ofReal_pow, hsq, ← Complex.ofReal_mul, inv_mul_cancel₀ h]
      simp
    rw [this, one_smul]


def kv (B : Matrix I I ℂ) (w : I → ℂ) : Matrix (I × I) I ℂ :=
  Matrix.of fun x z => B x.1 z * w x.2

lemma kv_apply (B ρ : Matrix I I ℂ) (w : I → ℂ) (x x' : I × I) :
    (kv B w * ρ * (kv B w)ᴴ) x x' = (B * ρ * Bᴴ) x.1 x'.1 * (w x.2 * star (w x'.2)) := by
  simp only [Matrix.mul_apply, kv, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul',
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma kv_conj_mul (B : Matrix I I ℂ) (w : I → ℂ) :
    (kv B w)ᴴ * (kv B w) = (∑ j, star (w j) * w j) • (Bᴴ * B) := by
  ext z z'
  simp only [Matrix.mul_apply, kv, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul',
    Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type]
  rw [Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring


variable {A : Type} [Fintype A] [DecidableEq A]

noncomputable def chanW (E : A → Matrix I I ℂ) (a : A) (y : I) : I → ℂ :=
  fun j => ((sc (E a) : ℝ) : ℂ) * E a j y

noncomputable def chanK (E : A → Matrix I I ℂ) (p : A × I) : Matrix (I × I) I ℂ :=
  kv (E p.1) (chanW E p.1 p.2)

lemma sum_w_sq (E : A → Matrix I I ℂ) (hH : ∀ a, (E a)ᴴ = E a) (hEE : ∀ a, E a * E a = E a)
    (a : A) (y : I) :
    ∑ j, star (chanW E a y j) * chanW E a y j = ((sc (E a) : ℝ) : ℂ) ^ 2 * E a y y := by
  have h1 : (E a)ᴴ * E a = E a := by rw [hH, hEE]
  have h2 := congrFun (congrFun h1 y) y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply] at h2
  unfold chanW
  have : ∀ j, star (((sc (E a) : ℝ) : ℂ) * E a j y) * (((sc (E a) : ℝ) : ℂ) * E a j y) =
      ((sc (E a) : ℝ) : ℂ) ^ 2 * (star (E a j y) * E a j y) := by
    intro j
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [this]
  rw [← Finset.mul_sum, h2]

lemma chan_complete (E : A → Matrix I I ℂ) (hH : ∀ a, (E a)ᴴ = E a)
    (hEE : ∀ a, E a * E a = E a) (hs : ∑ a, E a = 1) :
    ∑ p : A × I, (chanK E p)ᴴ * chanK E p = 1 := by
  rw [Fintype.sum_prod_type]
  have : ∀ a, ∑ y, (chanK E (a, y))ᴴ * chanK E (a, y) = E a := by
    intro a
    have h1 : (E a)ᴴ * E a = E a := by rw [hH, hEE]
    simp only [chanK]
    simp_rw [kv_conj_mul, sum_w_sq E hH hEE, h1]
    rw [← Finset.sum_smul, ← Finset.mul_sum]
    have := sc_sq_mul (E a) (hH a) (hEE a)
    rw [Matrix.trace] at this
    simpa [Matrix.diag] using this
  simp_rw [this]
  exact hs


lemma chan_entry (E : A → Matrix I I ℂ) (hH : ∀ a, (E a)ᴴ = E a) (hEE : ∀ a, E a * E a = E a)
    (hs : ∑ a, E a = 1) (ρ : Matrix I I ℂ) (x x' : I × I) :
    ((⟨A × I, chanK E, chan_complete E hH hEE hs⟩ : WildeQIT.QChannel I (I × I)).apply ρ) x x' =
      ∑ a, ((sc (E a) : ℝ) : ℂ) ^ 2 * (E a * ρ * E a) x.1 x'.1 * E a x.2 x'.2 := by
  unfold WildeQIT.QChannel.apply
  simp only [Matrix.sum_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  simp only [chanK, kv_apply, chanW]
  rw [← Finset.mul_sum]
  have h2 : ∀ y, ((sc (E a) : ℝ) : ℂ) * E a x.2 y * star (((sc (E a) : ℝ) : ℂ) * E a x'.2 y) =
      ((sc (E a) : ℝ) : ℂ) ^ 2 * (E a x.2 y * star (E a x'.2 y)) := by
    intro y
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [h2]
  rw [← Finset.mul_sum]
  have h3 : ∑ y, E a x.2 y * star (E a x'.2 y) = E a x.2 x'.2 := by
    have h4 : E a * (E a)ᴴ = E a := by rw [hH, hEE]
    have h5 := congrFun (congrFun h4 x.2) x'.2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h5
  rw [h3, hH a]
  ring


lemma chan_trR (E : A → Matrix I I ℂ) (hH : ∀ a, (E a)ᴴ = E a) (hEE : ∀ a, E a * E a = E a)
    (hs : ∑ a, E a = 1) (ρ : Matrix I I ℂ) :
    WildeQIT.partialTraceRight
      ((⟨A × I, chanK E, chan_complete E hH hEE hs⟩ : WildeQIT.QChannel I (I × I)).apply ρ) =
      ∑ a, E a * ρ * E a := by
  ext i j
  simp only [WildeQIT.partialTraceRight, Matrix.of_apply, chan_entry E hH hEE hs, Matrix.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.mul_sum]
  have h1 := sc_sq_mul (E a) (hH a) (hEE a)
  have h2 : ((((sc (E a) : ℝ) : ℂ) ^ 2 * (E a).trace) • E a) * ρ * E a = E a * ρ * E a := by
    rw [h1]
  rw [Matrix.smul_mul, Matrix.smul_mul] at h2
  have h3 := congrFun (congrFun h2 i) j
  simp only [Matrix.smul_apply, smul_eq_mul] at h3
  simp only [Matrix.trace, Matrix.diag] at h3
  linear_combination h3

lemma chan_trL (E : A → Matrix I I ℂ) (hH : ∀ a, (E a)ᴴ = E a) (hEE : ∀ a, E a * E a = E a)
    (hs : ∑ a, E a = 1) (ρ : Matrix I I ℂ) :
    WildeQIT.partialTraceLeft
      ((⟨A × I, chanK E, chan_complete E hH hEE hs⟩ : WildeQIT.QChannel I (I × I)).apply ρ) =
      ∑ a, (((sc (E a) : ℝ) : ℂ) ^ 2 * (E a * ρ).trace) • E a := by
  ext k l
  simp only [WildeQIT.partialTraceLeft, Matrix.of_apply, chan_entry E hH hEE hs, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  have h1 : (E a * ρ * E a).trace = (E a * ρ).trace := by
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hEE]
  rw [← h1, Matrix.trace]
  simp only [Matrix.diag, Finset.mul_sum, Finset.sum_mul]


lemma comp_key (B ρ : Matrix I I ℂ) (hH : Bᴴ = B) (hI : B * B = B) :
    (((sc B : ℝ) : ℂ) ^ 2 * B.trace) * (B * ρ).trace = (B * ρ).trace := by
  have h := sc_sq_mul B hH hI
  have h2 : ((((sc B : ℝ) : ℂ) ^ 2 * B.trace) • B * ρ).trace = (B * ρ).trace := by rw [h]
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at h2
  exact h2

lemma bc_core (E : A → Matrix I I ℂ) (hH : ∀ a, (E a)ᴴ = E a) (hEE : ∀ a, E a * E a = E a)
    (hs : ∑ a, E a = 1) (hE' : ∀ a b, E a * E b = if a = b then E a else 0)
    (P : Matrix I I ℂ) (S : Finset A) (hS : P = ∑ b ∈ S, E b) (ρ : Matrix I I ℂ) :
    (P * WildeQIT.partialTraceRight
      ((⟨A × I, chanK E, chan_complete E hH hEE hs⟩ : WildeQIT.QChannel I (I × I)).apply ρ)).trace
        = (P * ρ).trace ∧
    (P * WildeQIT.partialTraceLeft
      ((⟨A × I, chanK E, chan_complete E hH hEE hs⟩ : WildeQIT.QChannel I (I × I)).apply ρ)).trace
        = (P * ρ).trace := by
  have hPE : ∀ a, P * E a = if a ∈ S then E a else 0 := by
    intro a
    rw [hS, Finset.sum_mul]
    simp_rw [hE']
    simp [Finset.sum_ite_eq']
  have hcyc : ∀ a, (E a * ρ * E a).trace = (E a * ρ).trace := by
    intro a
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hEE]
  have hPρ : (P * ρ).trace = ∑ a ∈ S, (E a * ρ).trace := by
    rw [hS, Finset.sum_mul, Matrix.trace_sum]
  constructor
  · rw [chan_trR E hH hEE hs ρ, Finset.mul_sum, Matrix.trace_sum, hPρ]
    have key : ∀ a, (P * (E a * ρ * E a)).trace = if a ∈ S then (E a * ρ).trace else 0 := by
      intro a
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPE a]
      split_ifs
      · exact hcyc a
      · simp
    simp_rw [key]
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  · rw [chan_trL E hH hEE hs ρ, Finset.mul_sum, Matrix.trace_sum, hPρ]
    have key : ∀ a, (P * ((((sc (E a) : ℝ) : ℂ) ^ 2 * (E a * ρ).trace) • E a)).trace =
        if a ∈ S then (E a * ρ).trace else 0 := by
      intro a
      rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, hPE a]
      split_ifs
      · have := comp_key (E a) ρ (hH a) (hEE a)
        rw [mul_comm (((sc (E a) : ℝ) : ℂ) ^ 2) _, mul_assoc]
        calc (E a * ρ).trace * (((sc (E a) : ℝ) : ℂ) ^ 2 * (E a).trace)
            = (((sc (E a) : ℝ) : ℂ) ^ 2 * (E a).trace) * (E a * ρ).trace := by ring
          _ = (E a * ρ).trace := this
      · simp
    simp_rw [key]
    rw [Finset.sum_ite_mem, Finset.univ_inter]

end build


lemma backward {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q]
    (N : Q → WildeQIT.QChannel I I) (M : Q → Matrix I I ℂ)
    (hSharp : ∀ q, (MUT_pullback (N q) (M q)).IsHermitian ∧
      MUT_pullback (N q) (M q) * MUT_pullback (N q) (M q) = MUT_pullback (N q) (M q))
    (hcomm : ∀ q r, MUT_pullback (N q) (M q) * MUT_pullback (N r) (M r) =
      MUT_pullback (N r) (M r) * MUT_pullback (N q) (M q)) :
    ∃ C : WildeQIT.QChannel I (I × I), MUT_broadcastsTasks N M C := by
  obtain ⟨A, fA, dA, E, hH, hE', hs, hEP, hS⟩ :=
    exists_partition (fun q => MUT_pullback (N q) (M q)) (fun q => (hSharp q).1.eq)
      (fun q => (hSharp q).2) hcomm Finset.univ
  have hEE : ∀ a, E a * E a = E a := fun a => by simpa using hE' a a
  refine ⟨⟨A × I, chanK E, chan_complete E hH hEE hs⟩, ?_⟩
  intro ρ hρ q
  obtain ⟨S, hSq⟩ := hS q (Finset.mem_univ q)
  obtain ⟨h1, h2⟩ := bc_core E hH hEE hs hE' _ S hSq ρ
  refine ⟨?_, ?_⟩
  · rw [expect_apply, expect_apply, h1]
  · rw [expect_apply, expect_apply, h2]

end P2MBC

open P2MBC in
theorem solution {I Q : Type}
    [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Q] [Nonempty Q]
    (N : Q → WildeQIT.QChannel I I) (M : Q → Matrix I I ℂ)
    (hEffect : ∀ q, (M q).PosSemidef ∧ ((1 : Matrix I I ℂ) - M q).PosSemidef)
    (hSharp : ∀ q, (MUT_pullback (N q) (M q)).IsHermitian ∧
      MUT_pullback (N q) (M q) * MUT_pullback (N q) (M q) =
        MUT_pullback (N q) (M q)) :
    (∃ C : WildeQIT.QChannel I (I × I), MUT_broadcastsTasks N M C) ↔
      ∀ q r, MUT_pullback (N q) (M q) * MUT_pullback (N r) (M r) =
        MUT_pullback (N r) (M r) * MUT_pullback (N q) (M q) :=
  ⟨fun ⟨C, hC⟩ => forward N M hSharp C hC, fun h => backward N M hSharp h⟩
