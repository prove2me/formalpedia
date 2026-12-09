-- Prove2me | solution 1 for HKOT23.FiniteDecoder.exact_rounded_batch_operator
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T01:05:26.012284+00:00
-- url     : https://prove2.me/submissions/c071a0a8-3b49-478b-9c42-ababf8b846ce

import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Theorems.hex_9d.hex_96.Thm_HKOT23_dyadic_estimator_exact_power_of_two
import Theorems.hex_ba.hex_19.Thm_HKOT23_hermitian_dyadic_rounding
import Mathlib

set_option autoImplicit false
set_option linter.all false

namespace HKOT23.FiniteDecoder

def chopNumerator (f denominator : ℕ) (a : ℤ) : ℤ :=
  if a < 0 then -((2 : ℤ)^f * (-a) / denominator) else (2 : ℤ)^f * a / denominator

theorem chopNumerator_eq (f denominator : ℕ) (hd : 0 < denominator) (a : ℤ) :
    let x := (a : ℝ) / denominator
    chopNumerator f denominator a =
      if x < 0 then -⌊(2 : ℝ)^f * (-x)⌋ else ⌊(2 : ℝ)^f * x⌋ := by
  intro x
  have hdR : 0 < (denominator : ℝ) := by exact_mod_cast hd
  have hf (v : ℤ) :
      ⌊(2 : ℝ)^f * ((v : ℝ) / denominator)⌋ = (2 : ℤ)^f * v / denominator := by
    rw [← mul_div_assoc, Int.floor_div_natCast]
    have E : (2 : ℝ)^f * (v:ℝ) = (((2:ℤ)^f * v : ℤ):ℝ) := by push_cast; rfl
    rw [E, Int.floor_intCast]
  have hx : x < 0 ↔ a < 0 := by
    change (a : ℝ) / denominator < 0 ↔ a < 0
    rw [div_lt_iff₀ hdR,zero_mul,Int.cast_lt_zero]
  have hneg : -x = ((-a : ℤ) : ℝ) / denominator := by simp [x, neg_div]
  unfold chopNumerator
  by_cases h : a < 0
  · rw [if_pos h, if_pos (hx.mpr h), hneg, hf]
  · rw [if_neg h, if_neg (fun H => h (hx.mp H)), hf]

def projectorNumeratorRe (real imag : ℤ) (real' imag' : ℤ) : ℤ :=
  real * real' + imag * imag'

def projectorNumeratorIm (real imag : ℤ) (real' imag' : ℤ) : ℤ :=
  imag * real' - real * imag'

theorem projectorNumerator_quotients (denominator : ℕ) (hd : 0 < denominator)
    (a b c d : ℤ) :
    let u : ℂ := ((a : ℂ) + (b : ℂ) * Complex.I) / (denominator : ℂ)
    let v : ℂ := ((c : ℂ) + (d : ℂ) * Complex.I) / (denominator : ℂ)
    (u * star v).re = (projectorNumeratorRe a b c d : ℝ) / (denominator^2 : ℕ) ∧
    (u * star v).im = (projectorNumeratorIm a b c d : ℝ) / (denominator^2 : ℕ) := by
  intro u v
  have hn : (denominator : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [Complex.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im,
    u, v, Complex.div_natCast_re, Complex.div_natCast_im, projectorNumeratorRe, projectorNumeratorIm,
    Complex.add_re, Complex.add_im, Complex.intCast_re, Complex.intCast_im, Complex.I_re, Complex.I_im,
    mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add]
  push_cast
  constructor <;> field_simp [hn] <;> ring

theorem chopNumerator_neg (f denominator : ℕ) (a : ℤ) :
    chopNumerator f denominator (-a) = -chopNumerator f denominator a := by
  rcases lt_trichotomy a 0 with ha | ha | ha
  · have H : ¬ -a < 0 := by omega
    simp only [chopNumerator, if_pos ha, if_neg H, neg_neg]
  · subst a
    simp [chopNumerator]
  · have H : -a < 0 := by omega
    simp only [chopNumerator, if_pos H, if_neg ha.not_gt, neg_neg]

theorem exact_projector_rounding {d : ℕ} (f denominator : ℕ) (hd : 0 < denominator)
    (re im : Fin d → ℤ) :
    let x (i : Fin d) : ℂ := ((re i : ℂ) + (im i : ℂ)*Complex.I)/(denominator : ℂ)
    let chop (a : ℝ) : ℤ := if a < 0 then -⌊(2:ℝ)^f*(-a)⌋ else ⌊(2:ℝ)^f*a⌋
    let R (i j : Fin d) := chopNumerator f (denominator^2)
      (projectorNumeratorRe (re i) (im i) (re j) (im j))
    let S (i j : Fin d) := chopNumerator f (denominator^2)
      (projectorNumeratorIm (re i) (im i) (re j) (im j))
    (∀ i j, R i j = chop (x i * star (x j)).re ∧
      S i j = chop (x i * star (x j)).im) ∧
    (∀ i j, R i j = R j i) ∧ (∀ i j, S i j = -S j i) := by
  intro x chop R S
  have E (i j : Fin d) := projectorNumerator_quotients denominator hd (re i) (im i) (re j) (im j)
  refine ⟨?_,?_,?_⟩
  · intro i j
    have Hre : (x i * star (x j)).re =
        (projectorNumeratorRe (re i) (im i) (re j) (im j) : ℝ) / (denominator^2 : ℕ) :=
      (E i j).1
    have Him : (x i * star (x j)).im =
        (projectorNumeratorIm (re i) (im i) (re j) (im j) : ℝ) / (denominator^2 : ℕ) :=
      (E i j).2
    rw [Hre,Him]
    exact ⟨chopNumerator_eq f _ (pow_pos hd 2) _,chopNumerator_eq f _ (pow_pos hd 2) _⟩
  · intro i j
    unfold R
    congr 1
    unfold projectorNumeratorRe
    ring
  · intro i j
    have H : projectorNumeratorIm (re i) (im i) (re j) (im j) =
        -(projectorNumeratorIm (re j) (im j) (re i) (im i)) := by
      unfold projectorNumeratorIm
      ring
    unfold S
    rw [H, chopNumerator_neg]

end HKOT23.FiniteDecoder

open Matrix InnerProductSpace ContinuousLinearMap HKOT23 HKOT23.FiniteDecoder
open scoped Matrix.Norms.L2Operator

private theorem equal_operator_deviation {d : ℕ} (q : ℕ) (B : Section5IntegerMatrix d)
    (H : Matrix (Fin d) (Fin d) ℂ) (hH : H.IsHermitian)
    (hexact : ((2 : ℂ)^q)⁻¹ • B.toRational.toComplex = H)
    (u : EuclideanSpace ℂ (Fin d)) :
    IsSelfAdjoint (B.dyadicOperator q) ∧
      ‖B.dyadicOperator q - rankOne ℂ u u‖ = ‖vecMulVec u.ofLp (star u.ofLp) - H‖ := by
  let T := Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℂ)
  have he : T H = B.dyadicOperator q := by
    rw [← hexact, map_smul]
    rfl
  have hr : T (vecMulVec u.ofLp (star u.ofLp)) = rankOne ℂ u u := by
    have E : Matrix.toEuclideanLin (𝕜 := ℂ) (vecMulVec u.ofLp (star u.ofLp)) =
        rankOne ℂ u u := by
      apply (Matrix.toEuclideanLin (𝕜 := ℂ)).symm.injective
      rw [LinearEquiv.symm_apply_apply,symm_toEuclideanLin_rankOne]
    apply ContinuousLinearMap.coe_injective
    change (T _).toLinearMap = (rankOne ℂ u u).toLinearMap
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact E
  constructor
  · rw [← he]
    change star (T H) = T H
    rw [← map_star]
    exact congrArg T hH
  · rw [← he, ← hr, ← map_sub]
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact norm_sub_rev _ _

theorem solution {d : ℕ} (hd : 0 < d) (f h denominator : ℕ) (hden : 0 < denominator)
    (re im : Fin (2^h) → Fin d → ℤ)
    (U : Fin (2^h) → Matrix.unitaryGroup (Fin d) ℂ) (j : Fin (2^h) → Fin d)
    (hcol : ∀ t i, (U t).val i (j t) = ((re t i : ℂ) + (im t i : ℂ)*Complex.I)/(denominator:ℂ)) :
    let chop (a : ℝ) : ℤ := if a < 0 then -⌊(2:ℝ)^f*(-a)⌋ else ⌊(2:ℝ)^f*a⌋
    let divRound (a : ℤ) := if a < 0 then -((2:ℤ)^f*(-a)/((denominator^2:ℕ):ℤ))
      else (2:ℤ)^f*a/((denominator^2:ℕ):ℤ)
    let R (V : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
      fun x y => ((2:ℂ)^f)⁻¹ * ((chop (columnProjector V.val k x y).re:ℂ) +
        (chop (columnProjector V.val k x y).im:ℂ)*Complex.I)
    let G (t : Fin (2^h)) : Section5IntegerMatrix d :=
      ⟨fun x y => divRound (re t x*re t y+im t x*im t y),
       fun x y => divRound (im t x*re t y-re t x*im t y)⟩
    let B : Section5IntegerMatrix d :=
      ⟨fun x y => ((d:ℤ)+1)*(∑ t, (G t).re x y) - if x=y then (2:ℤ)^(f+h) else 0,
       fun x y => ((d:ℤ)+1)*(∑ t, (G t).im x y)⟩
    let estimate := (((d:ℝ)+1)/(2:ℝ)^h) • (∑ t, R (U t) (j t))-1
    (∀ V k, ‖R V k-columnProjector V.val k‖ ≤ 2*(d:ℝ)/(2:ℝ)^f) ∧
    IsSelfAdjoint (B.dyadicOperator (f+h)) ∧
    ∀ u : EuclideanSpace ℂ (Fin d),
      ‖B.dyadicOperator (f+h) - rankOne ℂ u u‖ = ‖vecMulVec u.ofLp (star u.ofLp) - estimate‖ := by
  intro chop divRound R G B estimate
  have H (t : Fin (2^h)) := exact_projector_rounding f denominator hden (re t) (im t)
  have hRe (t : Fin (2^h)) (i j : Fin d) : (G t).re i j = (G t).re j i :=
    (H t).2.1 i j
  have hIm (t : Fin (2^h)) (i j : Fin d) : (G t).im i j = -(G t).im j i :=
    (H t).2.2 i j
  have hg (t : Fin (2^h)) :
      ((2:ℂ)^f)⁻¹ • (G t).toRational.toComplex = R (U t) (j t) := by
    ext x y
    have Hxy := (H t).1 x y
    change (G t).re x y = chop _ ∧ (G t).im x y = chop _ at Hxy
    have E : columnProjector (U t).val (j t) x y =
        (((re t x:ℂ)+(im t x:ℂ)*Complex.I)/(denominator:ℂ)) *
          star (((re t y:ℂ)+(im t y:ℂ)*Complex.I)/(denominator:ℂ)) := by
      change (U t).val x (j t) * star ((U t).val y (j t)) = _
      rw [hcol,hcol]
    have hr : (G t).re x y = chop (columnProjector (U t).val (j t) x y).re :=
      E ▸ Hxy.1
    have hi : (G t).im x y = chop (columnProjector (U t).val (j t) x y).im :=
      E ▸ Hxy.2
    simpa [R,Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex,hr,hi]
  have hp (V : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
      (columnProjector V.val k).IsHermitian := by
    ext x y
    simp [columnProjector,Matrix.vecMulVec_apply,Matrix.conjTranspose_apply,mul_comm]
  have hR (V : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
      ‖R V k-columnProjector V.val k‖ ≤ 2*(d:ℝ)/(2:ℝ)^f := by
    let A := columnProjector V.val k
    let J : Section5IntegerMatrix d := ⟨fun i j => chop (A i j).re, fun i j => chop (A i j).im⟩
    have H : R V k = ((2:ℂ)^f)⁻¹ • J.toRational.toComplex := by
      ext i j
      dsimp [R,J,A,Section5IntegerMatrix.toRational,Section5RationalMatrix.toComplex]
      push_cast
      rfl
    rw [H]
    exact (HKOT23.hermitian_dyadic_rounding hd f _ (hp V k)).2
  obtain ⟨hExact,hH⟩ := HKOT23.dyadic_estimator_exact_power_of_two f h G hRe hIm
  change ((2:ℂ)^(f+h))⁻¹ • B.toRational.toComplex = _ at hExact
  have he : ((2:ℂ)^(f+h))⁻¹ • B.toRational.toComplex = estimate := by
    simp_rw [hg] at hExact
    have hc : (((d:ℝ)+1)/(2:ℝ)^h : ℂ) = ((d:ℂ)+1)/(2:ℂ)^h := by push_cast; rfl
    calc
      _ = (((d:ℂ)+1)/(2:ℂ)^h) • (∑ t, R (U t) (j t))-1 := hExact
      _ = estimate := by rw [← hc]; ext i j; simp [estimate,Matrix.smul_apply,Complex.real_smul,smul_eq_mul]
  have hHerm : estimate.IsHermitian := by
    rw [← he]
    change B.toRational.toComplex.IsHermitian at hH
    apply hH.smul
    simp [IsSelfAdjoint]
  exact ⟨hR,(equal_operator_deviation _ _ _ hHerm he 0).1,
    fun u => (equal_operator_deviation _ _ _ hHerm he u).2⟩
