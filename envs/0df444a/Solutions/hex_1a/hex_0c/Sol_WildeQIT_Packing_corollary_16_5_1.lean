-- Prove2me | solution 1 for WildeQIT.Packing.corollary_16_5_1
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T05:04:05.174428+00:00
-- url     : https://prove2.me/submissions/29ab05ae-46ef-4c80-bd74-826ab804d1f8

import Mathlib.Analysis.Complex.Basic
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_e9.hex_13.Def_WildeQIT_FinDist
import Definitions.hex_61.hex_a8.Def_WildeQIT_Packing_expectedState
import Definitions.hex_14.hex_f6.Def_WildeQIT_Packing_IsPOVM
import Definitions.hex_0f.hex_38.Def_WildeQIT_Packing_codeProb
import Mathlib.Algebra.Star.StarProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace PackAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]

lemma le_sqrt_self (S : Matrix n n ℂ) (h0 : 0 ≤ S) (h1 : S ≤ 1) : S ≤ CFC.sqrt S := by
  set q := CFC.sqrt S with hq
  have hq0 : 0 ≤ q := CFC.sqrt_nonneg S
  have hqq : q * q = S := CFC.sqrt_mul_sqrt_self S h0
  have hq1 : q ≤ 1 := by
    have := CFC.sqrt_le_sqrt S 1 h1
    rwa [CFC.sqrt_one] at this
  set r := CFC.sqrt q
  have hr : IsSelfAdjoint r := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg q)
  have hrr : r * r = q := CFC.sqrt_mul_sqrt_self q hq0
  have h2 : 0 ≤ star r * (1 - q) * r := star_left_conjugate_nonneg (sub_nonneg.mpr hq1) r
  rw [hr.star_eq] at h2
  have h3 : r * (1 - q) * r = q - S := by
    rw [← hqq, ← hrr]; noncomm_ring
  rw [h3] at h2
  exact sub_nonneg.mp h2

lemma hayashi_nagaoka (S T R : Matrix n n ℂ) (hS0 : 0 ≤ S) (hS1 : S ≤ 1) (hT : 0 ≤ T)
    (hR : IsSelfAdjoint R) (hRZ : R * CFC.sqrt (S + T) = 1) (hZR : CFC.sqrt (S + T) * R = 1) :
    1 - R * S * R ≤ 2 * (1 - S) + 4 * T := by
  set Z := CFC.sqrt (S + T) with hZdef
  have hST : 0 ≤ S + T := add_nonneg hS0 hT
  have hZZ : Z * Z = S + T := CFC.sqrt_mul_sqrt_self _ hST
  have hSZ : S ≤ Z := by
    refine (le_sqrt_self S hS0 hS1).trans ?_
    exact CFC.sqrt_le_sqrt S (S + T) (le_add_of_nonneg_right hT)
  have e1 : 1 - R * S * R = R * T * R := by
    have : R * (Z * Z) * R = 1 := by
      calc R * (Z * Z) * R = (R * Z) * (Z * R) := by noncomm_ring
        _ = 1 := by rw [hRZ, hZR, one_mul]
    rw [hZZ] at this
    rw [← this]; noncomm_ring
  have hRm : IsSelfAdjoint (R - 1) := hR.sub (IsSelfAdjoint.one _)
  have h2R : IsSelfAdjoint (2 - R) := (IsSelfAdjoint.ofNat 2).sub hR
  have s3 : R * T * R ≤ 2 * T + 2 * ((R - 1) * T * (R - 1)) := by
    have h := star_left_conjugate_nonneg hT (2 - R)
    rw [h2R.star_eq] at h
    rw [← sub_nonneg]
    have : 2 * T + 2 * ((R - 1) * T * (R - 1)) - R * T * R = (2 - R) * T * (2 - R) := by
      noncomm_ring
    rw [this]; exact h
  have s4 : (R - 1) * T * (R - 1) ≤ (R - 1) * (Z * Z) * (R - 1) := by
    rw [hZZ]
    exact hRm.conjugate_le_conjugate (le_add_of_nonneg_left hS0)
  have s5 : (R - 1) * (Z * Z) * (R - 1) = 1 - 2 * Z + (S + T) := by
    rw [← hZZ]
    calc (R - 1) * (Z * Z) * (R - 1) = (R * Z - Z) * (Z * R - Z) := by noncomm_ring
      _ = 1 - 2 * Z + Z * Z := by rw [hRZ, hZR]; noncomm_ring
  rw [e1]
  calc R * T * R ≤ 2 * T + 2 * ((R - 1) * T * (R - 1)) := s3
    _ ≤ 2 * T + 2 * (1 - 2 * Z + (S + T)) := by
        rw [← s5]
        have := s4
        rw [← sub_nonneg] at this ⊢
        have e : 2 * T + 2 * ((R - 1) * (Z * Z) * (R - 1)) - (2 * T + 2 * ((R - 1) * T * (R - 1)))
          = ((R - 1) * (Z * Z) * (R - 1) - (R - 1) * T * (R - 1)) + ((R - 1) * (Z * Z) * (R - 1) - (R - 1) * T * (R - 1)) := by
          noncomm_ring
        rw [e]; exact add_nonneg this this
    _ ≤ 2 * (1 - S) + 4 * T := by
        rw [← sub_nonneg]
        have e : 2 * (1 - S) + 4 * T - (2 * T + 2 * (1 - 2 * Z + (S + T))) = ((Z - S) + (Z - S)) + ((Z - S) + (Z - S)) := by
          noncomm_ring
        rw [e]
        have := sub_nonneg.mpr hSZ
        exact add_nonneg (add_nonneg this this) (add_nonneg this this)


lemma re_nonneg_of_psd {A : Matrix n n ℂ} (h : 0 ≤ A) : 0 ≤ A.trace.re := by
  have := (Matrix.nonneg_iff_posSemidef.mp h).trace_nonneg
  exact (Complex.nonneg_iff.mp this).1

lemma trace_mono {A B σ : Matrix n n ℂ} (hAB : A ≤ B) (hσ : 0 ≤ σ) :
    (A * σ).trace.re ≤ (B * σ).trace.re := by
  set r := CFC.sqrt σ
  have hr : IsSelfAdjoint r := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg σ)
  have hrr : r * r = σ := CFC.sqrt_mul_sqrt_self σ hσ
  have h := star_left_conjugate_nonneg (sub_nonneg.mpr hAB) r
  rw [hr.star_eq] at h
  have h2 := re_nonneg_of_psd h
  have e : (r * (B - A) * r).trace = (B * σ).trace - (A * σ).trace := by
    rw [Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hrr, Matrix.sub_mul, trace_sub]
  rw [e, Complex.sub_re] at h2
  linarith

lemma trace_nonneg_mul {A σ : Matrix n n ℂ} (hA : 0 ≤ A) (hσ : 0 ≤ σ) : 0 ≤ (A * σ).trace.re := by
  have := trace_mono hA hσ
  simpa using this

lemma proj_nonneg {Q : Matrix n n ℂ} (hQ : IsStarProjection Q) : 0 ≤ Q := by
  have h := star_mul_self_nonneg Q
  rwa [hQ.isSelfAdjoint.star_eq, hQ.isIdempotentElem.eq] at h

lemma proj_le_one {Q : Matrix n n ℂ} (hQ : IsStarProjection Q) : Q ≤ 1 := by
  have h := star_mul_self_nonneg (1 - Q)
  have hs : star (1 - Q) = 1 - Q := (IsSelfAdjoint.one _).sub hQ.isSelfAdjoint
  have hi : Q * Q = Q := hQ.isIdempotentElem.eq
  rw [hs] at h
  have e : (1 - Q) * (1 - Q) = 1 - Q := by
    calc (1 - Q) * (1 - Q) = 1 - Q - Q + Q * Q := by noncomm_ring
      _ = 1 - Q := by rw [hi]; abel
  rw [e] at h
  exact sub_nonneg.mp h

/-- the operator `Π Π_x Π` -/
lemma gamma_nonneg {P Q : Matrix n n ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    0 ≤ P * Q * P := by
  have h := star_left_conjugate_nonneg (proj_nonneg hQ) P
  rwa [hP.isSelfAdjoint.star_eq] at h

lemma gamma_le_one {P Q : Matrix n n ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q) :
    P * Q * P ≤ 1 := by
  have h1 := sub_nonneg.mpr (proj_le_one hP)
  have h2 := star_left_conjugate_nonneg (sub_nonneg.mpr (proj_le_one hQ)) P
  rw [hP.isSelfAdjoint.star_eq] at h2
  have hi : P * P = P := hP.isIdempotentElem.eq
  have e : 1 - P * Q * P = (1 - P) + P * (1 - Q) * P := by
    calc 1 - P * Q * P = (1 - P) + (P * P - P * Q * P) := by rw [hi]; abel
      _ = (1 - P) + P * (1 - Q) * P := by noncomm_ring
  rw [← sub_nonneg, e]
  exact add_nonneg h1 h2

/-- gentle-operator type bound -/
lemma gamma_trace_ge {P Q σ : Matrix n n ℂ} (hP : IsStarProjection P) (hQ : IsStarProjection Q)
    (hσ : 0 ≤ σ) (hσ1 : σ.trace = 1) (ε : ℝ) (hε0 : 0 < ε)
    (h1 : 1 - ε ≤ (P * σ).trace.re) (h2 : 1 - ε ≤ (Q * σ).trace.re) :
    1 - 2 * Real.sqrt ε ≤ (P * Q * P * σ).trace.re := by
  set s := Real.sqrt ε with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hε0
  have hss : s * s = ε := Real.mul_self_sqrt hε0.le
  have hPs : star P = P := hP.isSelfAdjoint.star_eq
  have hQs : star Q = Q := hQ.isSelfAdjoint.star_eq
  have hPP : P * P = P := hP.isIdempotentElem.eq
  have hQQ : Q * Q = Q := hQ.isIdempotentElem.eq
  set A := Q * P
  set B := Q * (1 - P)
  have hsA : star A = P * Q := by simp [A, star_mul, hPs, hQs]
  have hsB : star B = (1 - P) * Q := by simp [B, star_mul, hPs, hQs, star_sub]
  -- a = re Tr(A σ A*)
  have ha : (A * σ * star A).trace = (P * Q * P * σ).trace := by
    rw [hsA]
    calc (Q * P * σ * (P * Q)).trace = ((P * Q) * (Q * P * σ)).trace := by
          rw [trace_mul_comm]
      _ = (P * (Q * Q) * P * σ).trace := by congr 1; noncomm_ring
      _ = _ := by rw [hQQ]
  -- q(A+B) = Tr(Q σ)
  have hab : ((A + B) * σ * star (A + B)).trace = (Q * σ).trace := by
    have : A + B = Q := by simp only [A, B]; noncomm_ring
    rw [this, hQs, trace_mul_comm, ← Matrix.mul_assoc, hQQ]
  -- b ≤ ε
  have hb : (B * σ * star B).trace.re ≤ ε := by
    set Y := (1 - P) * σ * (1 - P)
    have hP1s : star (1 - P) = 1 - P := (IsSelfAdjoint.one _).sub hP.isSelfAdjoint
    have hY : 0 ≤ Y := by
      have := star_left_conjugate_nonneg hσ (1 - P); rwa [hP1s] at this
    have e1 : (B * σ * star B).trace = (Q * Y).trace := by
      rw [hsB]
      calc (Q * (1 - P) * σ * ((1 - P) * Q)).trace = ((Q * (1 - P) * σ * (1 - P)) * Q).trace := by
            congr 1; noncomm_ring
        _ = (Q * (Q * (1 - P) * σ * (1 - P))).trace := trace_mul_comm _ _
        _ = (Q * (Q * ((1 - P) * σ * (1 - P)))).trace := by congr 1; noncomm_ring
        _ = _ := by rw [← Matrix.mul_assoc, hQQ]
    have e2 : (Y).trace = 1 - (P * σ).trace := by
      have hPP1 : (1 - P) * (1 - P) = 1 - P := by
        calc (1 - P) * (1 - P) = 1 - P - P + P * P := by noncomm_ring
          _ = 1 - P := by rw [hPP]; abel
      calc Y.trace = ((1 - P) * ((1 - P) * σ)).trace := by
            calc Y.trace = (((1 - P) * σ) * (1 - P)).trace := rfl
              _ = ((1 - P) * ((1 - P) * σ)).trace := trace_mul_comm _ _
        _ = ((1 - P) * σ).trace := by rw [← Matrix.mul_assoc, hPP1]
        _ = _ := by rw [Matrix.sub_mul, trace_sub, Matrix.one_mul, hσ1]
    have := trace_mono (proj_le_one hQ) hY
    rw [Matrix.one_mul, e2, Complex.sub_re, Complex.one_re] at this
    rw [e1]; linarith
  -- nonneg of q(sA - B)
  have hq : 0 ≤ ((((s : ℂ) • A - B) * σ * star ((s : ℂ) • A - B))).trace.re := by
    apply re_nonneg_of_psd
    exact star_right_conjugate_nonneg hσ _
  have hqab : 0 ≤ 0 := le_refl _
  have expand1 : ((A + B) * σ * star (A + B)).trace.re = (A * σ * star A).trace.re
      + (B * σ * star B).trace.re + (A * σ * star B).trace.re + (B * σ * star A).trace.re := by
    rw [star_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
    simp only [trace_add, Complex.add_re]; ring
  have expand2 : ((((s : ℂ) • A - B) * σ * star ((s : ℂ) • A - B))).trace.re = s * s * (A * σ * star A).trace.re
      + (B * σ * star B).trace.re - s * (A * σ * star B).trace.re - s * (B * σ * star A).trace.re := by
    rw [star_sub, star_smul, Complex.star_def, Complex.conj_ofReal]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_smul,
      Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [ha] at expand1 expand2
  rw [hab] at expand1
  have hb0 : 0 ≤ (B * σ * star B).trace.re := re_nonneg_of_psd (star_right_conjugate_nonneg hσ _)
  nlinarith [mul_pos hs0 hs0]
end PackAux

open WildeQIT WildeQIT.Packing

namespace PackAux2

lemma code_total {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] (p : FinDist X) :
    ∑ c : ι → X, codeProb p c = 1 := by
  unfold codeProb
  rw [← Fintype.prod_sum (fun (_ : ι) (z : X) => p.prob z)]
  simp [p.sum_eq_one]

lemma code_nonneg {ι X : Type} [Fintype ι] [Fintype X] (p : FinDist X) (c : ι → X) :
    0 ≤ codeProb p c := Finset.prod_nonneg fun i _ => p.nonneg _

lemma code_pair {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (p : FinDist X) (m m' : ι) (hmm : m' ≠ m) (f : X → X → ℝ) :
    ∑ c : ι → X, codeProb p c * f (c m') (c m) = ∑ x, ∑ y, p.prob x * p.prob y * f x y := by
  classical
  let ind : X → X → ℝ := fun z w => if z = w then 1 else 0
  have hf : ∀ c : ι → X, f (c m') (c m) = ∑ x, ∑ y, ind (c m') x * ind (c m) y * f x y := by
    intro c
    simp [ind]
  let h : X → X → ι → X → ℝ := fun x y i z =>
    p.prob z * ((if i = m' then ind z x else 1) * (if i = m then ind z y else 1))
  have c1 : ∀ x y (c : ι → X), ∏ i, h x y i (c i) = codeProb p c * (ind (c m') x * ind (c m) y) := by
    intro x y c
    simp only [h, codeProb]
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    congr 1
    rw [Finset.prod_ite_eq' Finset.univ m' (fun i => ind (c i) x),
      Finset.prod_ite_eq' Finset.univ m (fun i => ind (c i) y)]
    simp
  have c2 : ∀ x y i, ∑ z, h x y i z = (if i = m' then p.prob x else 1) * (if i = m then p.prob y else 1) := by
    intro x y i
    by_cases h1 : i = m'
    · have h2 : i ≠ m := h1 ▸ hmm
      simp [h, h1, ind, hmm]
    · by_cases h2 : i = m
      · subst h2; simp [h, Ne.symm hmm, ind]
      · simp [h, h1, h2, p.sum_eq_one]
  have c3 : ∀ x y, ∑ c : ι → X, codeProb p c * (ind (c m') x * ind (c m) y) = p.prob x * p.prob y := by
    intro x y
    simp_rw [← c1 x y]
    rw [← Fintype.prod_sum (h x y)]
    simp_rw [c2 x y]
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.prod_ite_eq']
    simp
  calc ∑ c : ι → X, codeProb p c * f (c m') (c m)
      = ∑ c : ι → X, ∑ x, ∑ y, codeProb p c * (ind (c m') x * ind (c m) y) * f x y := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [hf c, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        ring
    _ = ∑ x, ∑ y, (∑ c : ι → X, codeProb p c * (ind (c m') x * ind (c m) y)) * f x y := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul]
    _ = _ := by simp_rw [c3]

end PackAux2

theorem packing_main {X n ι : Type} [Fintype X] [Fintype n] [DecidableEq n] [Fintype ι] [DecidableEq ι] [Nonempty ι] (p : FinDist X) (σ : X → Matrix n n ℂ) (hσ : ∀ x, IsDensityOperator (σ x)) (P : Matrix n n ℂ) (Px : X → Matrix n n ℂ) (hP : IsStarProjection P) (hPx : ∀ x, IsStarProjection (Px x)) (ε D d : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hD : 0 < D) (hd0 : 0 < d) (hdD : d < D) (h11 : ∀ x, 1 - ε ≤ (P * σ x).trace.re) (h12 : ∀ x, 1 - ε ≤ (Px x * σ x).trace.re) (h13 : ∀ x, (Px x).trace.re ≤ d) (h14 : (((1 / D : ℝ) : ℂ) • P - P * expectedState p σ * P).PosSemidef) : ∃ Λ : (ι → X) → ι → Matrix n n ℂ, (∀ c, IsPOVM (Λ c)) ∧ 1 - 2 * (ε + 2 * Real.sqrt ε) - 4 * (Fintype.card ι : ℝ) * d / D ≤ ∑ c : ι → X, codeProb p c * ((Fintype.card ι : ℝ)⁻¹ * ∑ m, (Λ c m * σ (c m)).trace.re) := by
  classical
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => Matrix.nonneg_iff_posSemidef.mpr (hσ x).1
  have hσ1 : ∀ x, (σ x).trace = 1 := fun x => (hσ x).2
  set s := Real.sqrt ε with hs
  set δ : ℝ := ε / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set M : ℝ := (Fintype.card ι : ℝ) with hMdef
  have hM : 0 < M := by
    simp only [hMdef]; exact_mod_cast Fintype.card_pos
  set Γ : X → Matrix n n ℂ := fun x => P * Px x * P with hΓ
  have hΓ0 : ∀ x, 0 ≤ Γ x := fun x => PackAux.gamma_nonneg hP (hPx x)
  have hΓ1 : ∀ x, Γ x ≤ 1 := fun x => PackAux.gamma_le_one hP (hPx x)
  have hδ1 : ∀ r : ℝ, 0 ≤ r → 0 ≤ r • (1 : Matrix n n ℂ) := fun r hr =>
    Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul hr)
  set A : (ι → X) → Matrix n n ℂ := fun c => ∑ m, Γ (c m) + δ • (1 : Matrix n n ℂ) with hAdef
  have hApd : ∀ c, (A c).PosDef := fun c => by
    have h1 : (∑ m, Γ (c m)).PosSemidef :=
      Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg fun m _ => hΓ0 _)
    exact Matrix.PosDef.posSemidef_add h1 (Matrix.PosDef.one.smul hδ0)
  have hA0 : ∀ c, 0 ≤ A c := fun c => Matrix.nonneg_iff_posSemidef.mpr (hApd c).posSemidef
  set Z : (ι → X) → Matrix n n ℂ := fun c => CFC.sqrt (A c) with hZdef
  have hZZ : ∀ c, Z c * Z c = A c := fun c => CFC.sqrt_mul_sqrt_self _ (hA0 c)
  have hZdet : ∀ c, IsUnit (Z c).det := fun c => by
    have h := (hApd c).det_pos.ne'
    rw [← hZZ c, Matrix.det_mul] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h)
  set R : (ι → X) → Matrix n n ℂ := fun c => (Z c)⁻¹ with hRdef
  have hRZ : ∀ c, R c * Z c = 1 := fun c => Matrix.nonsing_inv_mul _ (hZdet c)
  have hZR : ∀ c, Z c * R c = 1 := fun c => Matrix.mul_nonsing_inv _ (hZdet c)
  have hR : ∀ c, IsSelfAdjoint (R c) := fun c => by
    have hZh : (Z c).IsHermitian := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)
    exact hZh.inv
  have hRAR : ∀ c, R c * A c * R c = 1 := fun c => by
    rw [← hZZ c]
    calc R c * (Z c * Z c) * R c = (R c * Z c) * (Z c * R c) := by noncomm_ring
      _ = 1 := by rw [hRZ, hZR, one_mul]
  set Λ : (ι → X) → ι → Matrix n n ℂ :=
    fun c m => R c * (Γ (c m) + (δ / M) • (1 : Matrix n n ℂ)) * R c with hΛ
  have hΛ0 : ∀ c m, 0 ≤ Λ c m := fun c m => by
    have h := star_left_conjugate_nonneg
      (add_nonneg (hΓ0 (c m)) (hδ1 (δ / M) (by positivity))) (R c)
    rwa [(hR c).star_eq] at h
  -- per code / message bound
  have key : ∀ c m, 1 - 4 * s - 4 * δ - 4 * ∑ m' ∈ Finset.univ.erase m, (Γ (c m') * σ (c m)).trace.re
      ≤ (Λ c m * σ (c m)).trace.re := by
    intro c m
    set S := Γ (c m) with hSdef
    set T := ∑ m' ∈ Finset.univ.erase m, Γ (c m') + δ • (1 : Matrix n n ℂ) with hTdef
    have hST : S + T = A c := by
      simp only [hSdef, hTdef, hAdef]
      rw [← add_assoc, Finset.add_sum_erase Finset.univ (fun m' => Γ (c m')) (Finset.mem_univ m)]
    have hT0 : 0 ≤ T := add_nonneg (Finset.sum_nonneg fun _ _ => hΓ0 _) (hδ1 δ hδ0.le)
    have hn := PackAux.hayashi_nagaoka S T (R c) (hΓ0 _) (hΓ1 _) hT0 (hR c)
      (by rw [hST]; exact hRZ c) (by rw [hST]; exact hZR c)
    have ht := PackAux.trace_mono hn (hσ0 (c m))
    have e4 : (2 : Matrix n n ℂ) * (1 - S) + 4 * T = (1 - S) + (1 - S) + (T + T + T + T) := by
      rw [show (4 : Matrix n n ℂ) = 1 + 1 + 1 + 1 by norm_num, two_mul]
      simp only [add_mul, one_mul]
    have eT : (T * σ (c m)).trace.re
        = ∑ m' ∈ Finset.univ.erase m, (Γ (c m') * σ (c m)).trace.re + δ := by
      simp only [hTdef, Matrix.add_mul, Finset.sum_mul, trace_add, trace_sum, Complex.add_re,
        Complex.re_sum, Matrix.smul_mul, Matrix.one_mul, trace_smul, hσ1, Complex.smul_re,
        Complex.one_re, smul_eq_mul, mul_one]
    have eS : ((1 - S) * σ (c m)).trace.re = 1 - (S * σ (c m)).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hσ1, Complex.one_re]
    have eL : ((1 - R c * S * R c) * σ (c m)).trace.re = 1 - (R c * S * R c * σ (c m)).trace.re := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, Complex.sub_re, hσ1, Complex.one_re]
    rw [e4, eL] at ht
    simp only [Matrix.add_mul, trace_add, Complex.add_re] at ht
    rw [eS, eT] at ht
    have hα := PackAux.gamma_trace_ge hP (hPx (c m)) (hσ0 (c m)) (hσ1 (c m)) ε hε0 (h11 _) (h12 _)
    have eΛ : (Λ c m * σ (c m)).trace.re = (R c * S * R c * σ (c m)).trace.re
        + (R c * ((δ / M) • (1 : Matrix n n ℂ)) * R c * σ (c m)).trace.re := by
      simp only [hΛ, Matrix.mul_add, Matrix.add_mul, trace_add, Complex.add_re]
      rfl
    have hpos : 0 ≤ (R c * ((δ / M) • (1 : Matrix n n ℂ)) * R c * σ (c m)).trace.re := by
      apply PackAux.trace_nonneg_mul _ (hσ0 _)
      have h := star_left_conjugate_nonneg (hδ1 (δ / M) (by positivity)) (R c)
      rwa [(hR c).star_eq] at h
    rw [eΛ]
    have : (S * σ (c m)).trace.re = (P * Px (c m) * P * σ (c m)).trace.re := rfl
    linarith
  -- beta bound
  have hβ : ∀ x, ∑ y, p.prob y * (Γ x * σ y).trace.re ≤ d / D := by
    intro x
    set σb := expectedState p σ
    have e1 : (Γ x * σb).trace.re = ∑ y, p.prob y * (Γ x * σ y).trace.re := by
      simp only [σb, expectedState, Matrix.mul_sum, trace_sum, Complex.re_sum, Matrix.mul_smul,
        trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    have e2 : (Γ x * σb).trace = ((P * σb * P) * Px x).trace := by
      simp only [hΓ]
      calc (P * Px x * P * σb).trace = (P * (Px x * P * σb)).trace := by congr 1; noncomm_ring
        _ = (Px x * P * σb * P).trace := trace_mul_comm _ _
        _ = (Px x * (P * σb * P)).trace := by congr 1; noncomm_ring
        _ = _ := trace_mul_comm _ _
    have hle : P * σb * P ≤ ((1 / D : ℝ) : ℂ) • P := Matrix.le_iff.mpr h14
    have t1 := PackAux.trace_mono hle (PackAux.proj_nonneg (hPx x))
    have t2 := PackAux.trace_mono (PackAux.proj_le_one hP) (PackAux.proj_nonneg (hPx x))
    rw [Matrix.one_mul] at t2
    rw [Matrix.smul_mul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at t1
    rw [← e1, e2]
    have h13x := h13 x
    calc ((P * σb * P) * Px x).trace.re ≤ 1 / D * (P * Px x).trace.re := t1
      _ ≤ 1 / D * d := by gcongr; linarith
      _ = d / D := by ring
  have hpair : ∀ m m' : ι, m' ≠ m →
      ∑ c : ι → X, codeProb p c * (Γ (c m') * σ (c m)).trace.re ≤ d / D := by
    intro m m' hmm
    rw [PackAux2.code_pair p m m' hmm (fun x y => (Γ x * σ y).trace.re)]
    calc ∑ x, ∑ y, p.prob x * p.prob y * (Γ x * σ y).trace.re
        = ∑ x, p.prob x * ∑ y, p.prob y * (Γ x * σ y).trace.re := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => ?_; ring
      _ ≤ ∑ x, p.prob x * (d / D) := Finset.sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hβ x) (p.nonneg x)
      _ = d / D := by rw [← Finset.sum_mul, p.sum_eq_one, one_mul]
  -- assembly
  set K := 1 - 4 * s - 4 * δ with hK
  set E : (ι → X) → ℝ := fun c => ∑ m, ∑ m' ∈ Finset.univ.erase m, (Γ (c m') * σ (c m)).trace.re with hE
  have hc : ∀ c, K - 4 * M⁻¹ * E c ≤ M⁻¹ * ∑ m, (Λ c m * σ (c m)).trace.re := by
    intro c
    have h1 : ∑ m, (K - 4 * ∑ m' ∈ Finset.univ.erase m, (Γ (c m') * σ (c m)).trace.re)
        ≤ ∑ m, (Λ c m * σ (c m)).trace.re := Finset.sum_le_sum fun m _ => key c m
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hM.le)
    have h3 : M⁻¹ * (↑(Fintype.card ι) * K - 4 * E c) = K - 4 * M⁻¹ * E c := by
      rw [← hMdef]; field_simp
    rw [h3] at h2
    exact h2
  have hEb : ∑ c : ι → X, codeProb p c * E c ≤ M * (M * (d / D)) := by
    have e : ∑ c : ι → X, codeProb p c * E c = ∑ m, ∑ m' ∈ Finset.univ.erase m,
        ∑ c : ι → X, codeProb p c * (Γ (c m') * σ (c m)).trace.re := by
      simp only [hE, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.sum_comm]
    rw [e]
    have hdD' : 0 ≤ d / D := by positivity
    calc ∑ m, ∑ m' ∈ Finset.univ.erase m, ∑ c : ι → X, codeProb p c * (Γ (c m') * σ (c m)).trace.re
        ≤ ∑ m : ι, ∑ m' ∈ Finset.univ.erase m, d / D := Finset.sum_le_sum fun m _ =>
          Finset.sum_le_sum fun m' hm' => hpair m m' (Finset.ne_of_mem_erase hm')
      _ ≤ ∑ m : ι, ∑ m' : ι, d / D := Finset.sum_le_sum fun m _ =>
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => hdD'
      _ = M * (M * (d / D)) := by simp [Finset.sum_const, Finset.card_univ, hMdef]
  have htot := PackAux2.code_total (ι := ι) p
  refine ⟨Λ, fun c => ⟨fun m => Matrix.nonneg_iff_posSemidef.mp (hΛ0 c m), ?_⟩, ?_⟩
  · calc ∑ m, Λ c m = R c * A c * R c := by
          simp only [hΛ, hAdef]
          rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib]
          congr 3
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
          congr 1
          rw [← hMdef]; field_simp
      _ = 1 := hRAR c
  calc 1 - 2 * (ε + 2 * s) - 4 * M * d / D
      = K * 1 - 4 * M⁻¹ * (M * (M * (d / D))) := by
        simp only [hK, hδ]; field_simp; ring
    _ ≤ K * (∑ c : ι → X, codeProb p c) - 4 * M⁻¹ * ∑ c : ι → X, codeProb p c * E c := by
        rw [htot]
        have : 0 ≤ 4 * M⁻¹ := by positivity
        nlinarith [mul_le_mul_of_nonneg_left hEb this]
    _ = ∑ c : ι → X, codeProb p c * (K - 4 * M⁻¹ * E c) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_; ring
    _ ≤ _ := Finset.sum_le_sum fun c _ =>
        mul_le_mul_of_nonneg_left (hc c) (PackAux2.code_nonneg p c)


theorem solution {X n ι : Type} [Fintype X] [Fintype n] [DecidableEq n] [Fintype ι] [Nonempty ι] (p : FinDist X) (σ : X → Matrix n n ℂ) (hσ : ∀ x, IsDensityOperator (σ x)) (P : Matrix n n ℂ) (Px : X → Matrix n n ℂ) (hP : IsStarProjection P) (hPx : ∀ x, IsStarProjection (Px x)) (ε D d : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hd0 : 0 < d) (hdD : d < D) (h70 : ∀ x, 1 - ε ≤ (P * σ x).trace.re) (h71 : ∀ x, 1 - ε ≤ (Px x * σ x).trace.re) (h72 : ∀ x, (Px x).trace.re ≤ d) (h73 : (((1 / D : ℝ) : ℂ) • P - P * expectedState p σ * P).PosSemidef) : ∃ c : ι → X, ∃ Λ : ι → Matrix n n ℂ, IsPOVM Λ ∧ ∀ m, 1 - 4 * (ε + 2 * Real.sqrt ε) - 16 * (Fintype.card ι : ℝ) * d / D ≤ (Λ m * σ (c m)).trace.re := by
  classical
  have hD : 0 < D := hd0.trans hdD
  have hσ0 : ∀ x, 0 ≤ σ x := fun x => Matrix.nonneg_iff_posSemidef.mpr (hσ x).1
  have hσ1 : ∀ x, (σ x).trace = 1 := fun x => (hσ x).2
  obtain ⟨Λ', hΛ', hbound⟩ := packing_main (ι := ι × Bool) p σ hσ P Px hP hPx ε D d hε0 hε1 hD hd0 hdD
    h70 h71 h72 h73
  set M : ℝ := (Fintype.card ι : ℝ) with hMdef
  have hM : 0 < M := by simp only [hMdef]; exact_mod_cast Fintype.card_pos
  have hcard2 : ((Fintype.card (ι × Bool) : ℕ) : ℝ) = 2 * M := by
    simp [Fintype.card_prod, hMdef]; ring
  rw [hcard2] at hbound
  set η := ε + 2 * Real.sqrt ε with hη
  have hη0 : 0 ≤ η := by positivity
  set e := 2 * η + 8 * M * d / D with he
  have he0 : 0 < e := by positivity
  set F : ((ι × Bool) → X) → ℝ := fun c =>
    (2 * M)⁻¹ * ∑ j, (Λ' c j * σ (c j)).trace.re with hF
  have hX : Nonempty X := by
    rcases isEmpty_or_nonempty X with h | h
    · have := p.sum_eq_one; simp at this
    · exact h
  obtain ⟨c', -, hc'⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
  have hFc : 1 - e ≤ F c' := by
    have h1 : ∑ c : (ι × Bool) → X, codeProb p c * F c ≤ ∑ c : (ι × Bool) → X, codeProb p c * F c' :=
      Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hc' c (Finset.mem_univ _))
        (PackAux2.code_nonneg p c)
    rw [← Finset.sum_mul, PackAux2.code_total, one_mul] at h1
    have : 1 - e = 1 - 2 * η - 4 * (2 * M) * d / D := by simp only [he]; ring
    rw [this]
    exact hbound.trans h1
  set t : ι × Bool → ℝ := fun j => (Λ' c' j * σ (c' j)).trace.re with ht
  have ht1 : ∀ j, t j ≤ 1 := by
    intro j
    have hle : Λ' c' j ≤ 1 := by
      rw [← (hΛ' c').2, ← Finset.add_sum_erase Finset.univ (Λ' c') (Finset.mem_univ j)]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun k _ =>
        Matrix.nonneg_iff_posSemidef.mpr ((hΛ' c').1 k))
    have := PackAux.trace_mono hle (hσ0 (c' j))
    rw [Matrix.one_mul, hσ1, Complex.one_re] at this
    exact this
  have hsum : ∑ j, (1 - t j) ≤ 2 * M * e := by
    have h2 : (2 * M) * (1 - e) ≤ ∑ j, t j := by
      have := mul_le_mul_of_nonneg_left hFc (by positivity : (0:ℝ) ≤ 2 * M)
      simp only [hF] at this
      rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at this
      exact this
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, hcard2]
    nlinarith
  -- bad set
  set bad := Finset.univ.filter (fun j : ι × Bool => 2 * e < 1 - t j) with hbad
  have hbadc : ((bad.card : ℕ) : ℝ) ≤ M := by
    have h1 : (bad.card : ℝ) * (2 * e) ≤ ∑ j ∈ bad, (1 - t j) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2.le
    have h2 : ∑ j ∈ bad, (1 - t j) ≤ ∑ j, (1 - t j) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ => by
        linarith [ht1 j]
    have h3 : (bad.card : ℝ) * e ≤ M * e := by nlinarith
    exact le_of_mul_le_mul_right h3 he0
  have hgood : Fintype.card ι ≤ Fintype.card {j : ι × Bool // ¬ (2 * e < 1 - t j)} := by
    rw [Fintype.card_subtype]
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (ι × Bool)))
      (fun j : ι × Bool => 2 * e < 1 - t j)
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_bool] at h
    have hb : bad.card ≤ Fintype.card ι := by
      have : ((bad.card : ℕ) : ℝ) ≤ ((Fintype.card ι : ℕ) : ℝ) := hbadc
      exact_mod_cast this
    simp only [hbad] at hb
    omega
  obtain ⟨emb⟩ := Function.Embedding.nonempty_of_card_le hgood
  let g : ι → ι × Bool := fun m => (emb m).1
  have hg : Function.Injective g := fun a b h => emb.injective (Subtype.ext h)
  have hgood' : ∀ m, 1 - t (g m) ≤ 2 * e := fun m => not_lt.mp (emb m).2
  set Sg : Finset (ι × Bool) := Finset.univ.map ⟨g, hg⟩ with hSg
  obtain ⟨m0⟩ := (inferInstance : Nonempty ι)
  let Λ : ι → Matrix n n ℂ := fun m =>
    Λ' c' (g m) + if m = m0 then ∑ j ∈ Sgᶜ, Λ' c' j else 0
  have hrest0 : 0 ≤ ∑ j ∈ Sgᶜ, Λ' c' j :=
    Finset.sum_nonneg fun k _ => Matrix.nonneg_iff_posSemidef.mpr ((hΛ' c').1 k)
  have hextra : ∀ m, 0 ≤ (if m = m0 then ∑ j ∈ Sgᶜ, Λ' c' j else 0) := fun m => by
    split_ifs
    · exact hrest0
    · exact le_refl _
  refine ⟨fun m => c' (g m), Λ, ⟨fun m => ?_, ?_⟩, fun m => ?_⟩
  · exact Matrix.nonneg_iff_posSemidef.mp
      (add_nonneg (Matrix.nonneg_iff_posSemidef.mpr ((hΛ' c').1 _)) (hextra m))
  · simp only [Λ]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ m0, if_pos (Finset.mem_univ _)]
    have : ∑ m, Λ' c' (g m) = ∑ j ∈ Sg, Λ' c' j := by
      rw [hSg, Finset.sum_map]; rfl
    rw [this, Finset.sum_add_sum_compl, (hΛ' c').2]
  · have h1 := PackAux.trace_nonneg_mul (hextra m) (hσ0 (c' (g m)))
    have e1 : (Λ m * σ (c' (g m))).trace.re = t (g m)
        + ((if m = m0 then ∑ j ∈ Sgᶜ, Λ' c' j else 0) * σ (c' (g m))).trace.re := by
      simp only [Λ, ht, Matrix.add_mul, trace_add, Complex.add_re]
    rw [e1]
    have := hgood' m
    have : 1 - 4 * (ε + 2 * Real.sqrt ε) - 16 * M * d / D = 1 - 2 * e := by
      simp only [he, hη]; ring
    rw [this]
    linarith
