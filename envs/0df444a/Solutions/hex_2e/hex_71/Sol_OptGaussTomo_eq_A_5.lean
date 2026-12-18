-- Prove2me | solution 1 for OptGaussTomo.eq_A_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T00:43:21.980011+00:00
-- url     : https://prove2.me/submissions/3b9ceffd-795e-45fb-984a-5b8124a0056c

import Mathlib
import Definitions.hex_71.hex_38.Def_WildeQIT_Schumacher_tensorPow
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Theorems.hex_c8.hex_a4.Thm_BosonicLearn_effect_trace_pairing

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.unusedVariables false

open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (traceSize NuclearExpansion)
open QAlgorithms.RealRegisters (Hilbert)
open Matrix
open scoped ENNReal

namespace EqA5

variable {J : Type} [Fintype J] [DecidableEq J]

lemma memL (f : J → ℂ) : Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  exact Summable.of_finite

noncomputable def toL (f : J → ℂ) : Hilbert J := ⟨f, memL f⟩

@[simp] lemma toL_apply (f : J → ℂ) (j : J) : (toL f : J → ℂ) j = f j := rfl

lemma toL_inner (f g : J → ℂ) : inner ℂ (toL f) (toL g) = star f ⬝ᵥ g := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  simp [dotProduct, RCLike.inner_apply, mul_comm]

lemma toL_norm_sq (f : J → ℂ) : (‖toL f‖ ^ 2 : ℝ) = (star f ⬝ᵥ f).re := by
  have h := @inner_self_eq_norm_sq ℂ _ _ _ _ (toL f)
  rw [toL_inner] at h
  rw [← h]; rfl

lemma inner_lp (z : Hilbert J) (g : J → ℂ) : inner ℂ (toL g) z = ∑ j, star (g j) * (z : J → ℂ) j := by
  rw [lp.inner_eq_tsum, tsum_fintype]
  simp [RCLike.inner_apply, mul_comm]

lemma star_dot_swap (u v : J → ℂ) : star v ⬝ᵥ u = star (star u ⬝ᵥ v) := by
  simp only [dotProduct, star_sum, Pi.star_apply, star_mul', star_star]
  refine Finset.sum_congr rfl (fun i _ => by ring)

lemma dot_smul_smul (c d : ℂ) (u v : J → ℂ) : star (c • u) ⬝ᵥ (d • v) = star c * d * (star u ⬝ᵥ v) := by
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma dot_sub_sub (u v : J → ℂ) : star (u - v) ⬝ᵥ (u - v) = star u ⬝ᵥ u - star u ⬝ᵥ v - star v ⬝ᵥ u + star v ⬝ᵥ v := by
  rw [star_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]; ring
lemma dot_add_add (u v : J → ℂ) : star (u + v) ⬝ᵥ (u + v) = star u ⬝ᵥ u + star u ⬝ᵥ v + star v ⬝ᵥ u + star v ⬝ᵥ v := by
  rw [star_add, add_dotProduct, dotProduct_add, dotProduct_add]; ring
lemma dot_sub_add (u v : J → ℂ) : star (u - v) ⬝ᵥ (u + v) = star u ⬝ᵥ u + star u ⬝ᵥ v - star v ⬝ᵥ u - star v ⬝ᵥ v := by
  rw [star_sub, sub_dotProduct, dotProduct_add, dotProduct_add]; ring
lemma dot_add_sub (u v : J → ℂ) : star (u + v) ⬝ᵥ (u - v) = star u ⬝ᵥ u - star u ⬝ᵥ v + star v ⬝ᵥ u - star v ⬝ᵥ v := by
  rw [star_add, add_dotProduct, dotProduct_sub, dotProduct_sub]; ring

noncomputable def fv (Ψ Φ : J → ℂ) (a : ℝ) : J → ℂ := (((Real.sqrt (2 - 2 * a))⁻¹ : ℝ) : ℂ) • (Ψ - Φ)
noncomputable def gv (Ψ Φ : J → ℂ) (a : ℝ) : J → ℂ := (((Real.sqrt (2 + 2 * a))⁻¹ : ℝ) : ℂ) • (Ψ + Φ)

section Setup

variable (Ψ Φ : J → ℂ) (a : ℝ) (hΨ : star Ψ ⬝ᵥ Ψ = 1) (hΦ : star Φ ⬝ᵥ Φ = 1)
  (ha : star Ψ ⬝ᵥ Φ = (a : ℂ)) (ha0 : 0 ≤ a) (ha1 : a < 1)

include hΨ hΦ ha ha0 ha1

lemma haR : star Φ ⬝ᵥ Ψ = (a : ℂ) := by
  rw [star_dot_swap, ha, Complex.star_def, Complex.conj_ofReal]

lemma f_norm : star (fv Ψ Φ a) ⬝ᵥ fv Ψ Φ a = 1 := by
  have hb := haR Ψ Φ a hΨ hΦ ha ha0 ha1
  unfold fv
  rw [dot_smul_smul, dot_sub_sub, hΨ, hΦ, ha, hb, Complex.star_def, Complex.conj_ofReal]
  have h1 : (0 : ℝ) < 2 - 2 * a := by linarith
  have h2 := Real.sq_sqrt h1.le
  have h3 : Real.sqrt (2 - 2 * a) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  rw [← Complex.ofReal_mul]
  have : (Real.sqrt (2 - 2 * a))⁻¹ * (Real.sqrt (2 - 2 * a))⁻¹ * (2 - 2 * a) = 1 := by
    rw [← mul_inv, ← sq, h2, inv_mul_cancel₀ h1.ne']
  calc ((((Real.sqrt (2 - 2 * a))⁻¹ * (Real.sqrt (2 - 2 * a))⁻¹ : ℝ) : ℂ) * (1 - (a : ℂ) - (a : ℂ) + 1))
      = (((Real.sqrt (2 - 2 * a))⁻¹ * (Real.sqrt (2 - 2 * a))⁻¹ * (2 - 2 * a) : ℝ) : ℂ) := by push_cast; ring
    _ = 1 := by rw [this]; simp

lemma g_norm : star (gv Ψ Φ a) ⬝ᵥ gv Ψ Φ a = 1 := by
  have hb := haR Ψ Φ a hΨ hΦ ha ha0 ha1
  unfold gv
  rw [dot_smul_smul, dot_add_add, hΨ, hΦ, ha, hb, Complex.star_def, Complex.conj_ofReal]
  have h1 : (0 : ℝ) < 2 + 2 * a := by linarith
  have h2 := Real.sq_sqrt h1.le
  have h3 : Real.sqrt (2 + 2 * a) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  rw [← Complex.ofReal_mul]
  have : (Real.sqrt (2 + 2 * a))⁻¹ * (Real.sqrt (2 + 2 * a))⁻¹ * (2 + 2 * a) = 1 := by
    rw [← mul_inv, ← sq, h2, inv_mul_cancel₀ h1.ne']
  calc ((((Real.sqrt (2 + 2 * a))⁻¹ * (Real.sqrt (2 + 2 * a))⁻¹ : ℝ) : ℂ) * (1 + (a : ℂ) + (a : ℂ) + 1))
      = (((Real.sqrt (2 + 2 * a))⁻¹ * (Real.sqrt (2 + 2 * a))⁻¹ * (2 + 2 * a) : ℝ) : ℂ) := by push_cast; ring
    _ = 1 := by rw [this]; simp

lemma fg_orth : star (fv Ψ Φ a) ⬝ᵥ gv Ψ Φ a = 0 := by
  have hb := haR Ψ Φ a hΨ hΦ ha ha0 ha1
  unfold fv gv
  rw [dot_smul_smul, dot_sub_add, hΨ, hΦ, ha, hb]; ring

lemma gf_orth : star (gv Ψ Φ a) ⬝ᵥ fv Ψ Φ a = 0 := by
  have hb := haR Ψ Φ a hΨ hΦ ha ha0 ha1
  unfold fv gv
  rw [dot_smul_smul, dot_add_sub, hΨ, hΦ, ha, hb]; ring

lemma decomp : vecMulVec Ψ (star Ψ) - vecMulVec Φ (star Φ) =
    ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) • (vecMulVec (fv Ψ Φ a) (star (gv Ψ Φ a)) + vecMulVec (gv Ψ Φ a) (star (fv Ψ Φ a))) := by
  have h1 : (0 : ℝ) < 2 - 2 * a := by linarith
  have h1' : (0 : ℝ) < 2 + 2 * a := by linarith
  have hab : Real.sqrt (1 - a ^ 2) * (Real.sqrt (2 - 2 * a))⁻¹ * (Real.sqrt (2 + 2 * a))⁻¹ = 1 / 2 := by
    have e : Real.sqrt (2 - 2 * a) * Real.sqrt (2 + 2 * a) = 2 * Real.sqrt (1 - a ^ 2) := by
      rw [← Real.sqrt_mul h1.le, show (2 - 2 * a) * (2 + 2 * a) = 2 ^ 2 * (1 - a ^ 2) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    have hs : 0 < Real.sqrt (1 - a ^ 2) := Real.sqrt_pos.mpr (by nlinarith)
    rw [mul_assoc, ← mul_inv, e]
    field_simp
  ext i j
  simp only [fv, gv, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply,
    Pi.star_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul, star_mul', star_sub, star_add, Complex.star_def,
    Complex.conj_ofReal]
  have hc : ((Real.sqrt (1 - a ^ 2) : ℝ) : ℂ) * (((Real.sqrt (2 - 2 * a))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt (2 + 2 * a))⁻¹ : ℝ) : ℂ) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hab]; push_cast; ring
  linear_combination (-(Ψ i - Φ i) * (starRingEnd ℂ (Ψ j) + starRingEnd ℂ (Φ j)) -
    (Ψ i + Φ i) * (starRingEnd ℂ (Ψ j) - starRingEnd ℂ (Φ j))) * hc

end Setup

section Helstrom

lemma trace_mul_proj (E : Matrix J J ℂ) (u : J → ℂ) : (E * vecMulVec u (star u)).trace = star u ⬝ᵥ (E *ᵥ u) := by
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

lemma effect_bounds (E : Matrix J J ℂ) (hE : E.PosSemidef) (hE' : (1 - E).PosSemidef) (u : J → ℂ)
    (hu : star u ⬝ᵥ u = 1) : 0 ≤ (star u ⬝ᵥ (E *ᵥ u)).re ∧ (star u ⬝ᵥ (E *ᵥ u)).re ≤ 1 := by
  have h1 := hE.dotProduct_mulVec_nonneg u
  have h2 := hE'.dotProduct_mulVec_nonneg u
  rw [sub_mulVec, one_mulVec, dotProduct_sub, hu] at h2
  refine ⟨(Complex.nonneg_iff.mp h1).1, ?_⟩
  have := (Complex.nonneg_iff.mp h2).1
  simp only [Complex.sub_re, Complex.one_re] at this
  linarith

lemma proj_psd (e : J → ℂ) (he : star e ⬝ᵥ e = 1) : (1 - vecMulVec e (star e)).PosSemidef := by
  have hH : (1 - vecMulVec e (star e))ᴴ = 1 - vecMulVec e (star e) := by
    rw [conjTranspose_sub, conjTranspose_one, conjTranspose_vecMulVec, star_star]
  have hI : (1 - vecMulVec e (star e)) * (1 - vecMulVec e (star e)) = 1 - vecMulVec e (star e) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, vecMulVec_mul_vecMulVec, he, one_smul]
    abel
  have := posSemidef_conjTranspose_mul_self (1 - vecMulVec e (star e))
  rwa [hH, hI] at this

lemma helstrom (Ψ Φ f g : J → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1) (hff : star f ⬝ᵥ f = 1) (hgg : star g ⬝ᵥ g = 1)
    (hfg : star f ⬝ᵥ g = 0) (hgf : star g ⬝ᵥ f = 0) (b : ℝ) (hb : 0 ≤ b)
    (hX : vecMulVec Ψ (star Ψ) - vecMulVec Φ (star Φ) = (b : ℂ) • (vecMulVec f (star g) + vecMulVec g (star f))) :
    sInf {p : ℝ | ∃ E : Matrix J J ℂ, E.PosSemidef ∧ (1 - E).PosSemidef ∧
      p = ((1 - E) * vecMulVec Ψ (star Ψ)).trace.re / 2 + (E * vecMulVec Φ (star Φ)).trace.re / 2} = (1 - b) / 2 := by
  set ep : J → ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (f + g) with hep
  set em : J → ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (f - g) with hem
  have hs2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) * ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = 1 / 2 := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]; push_cast; ring
  have hstar : star ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  have hpp : star ep ⬝ᵥ ep = 1 := by
    rw [hep, dot_smul_smul, dot_add_add, hff, hgg, hfg, hgf, hstar, hs2]; ring
  have hmm : star em ⬝ᵥ em = 1 := by
    rw [hem, dot_smul_smul, dot_sub_sub, hff, hgg, hfg, hgf, hstar, hs2]; ring
  have hpm : star ep ⬝ᵥ em = 0 := by
    rw [hep, hem, dot_smul_smul, dot_add_sub, hff, hgg, hfg, hgf, hstar, hs2]; ring
  have hW : vecMulVec f (star g) + vecMulVec g (star f) = vecMulVec ep (star ep) - vecMulVec em (star em) := by
    ext i j
    simp only [hep, hem, Matrix.add_apply, Matrix.sub_apply, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
      Pi.add_apply, Pi.sub_apply, smul_eq_mul, star_mul', star_add, star_sub, hstar]
    linear_combination (-(f i + g i) * (star (f j) + star (g j)) + (f i - g i) * (star (f j) - star (g j))) * hs2
  have htrρ : (vecMulVec Ψ (star Ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hΨ]
  have hp_eq : ∀ E : Matrix J J ℂ, ((1 - E) * vecMulVec Ψ (star Ψ)).trace.re / 2 + (E * vecMulVec Φ (star Φ)).trace.re / 2 =
      (1 - (b * ((star ep ⬝ᵥ (E *ᵥ ep)).re - (star em ⬝ᵥ (E *ᵥ em)).re))) / 2 := by
    intro E
    have h1 : ((1 - E) * vecMulVec Ψ (star Ψ)).trace = 1 - (E * vecMulVec Ψ (star Ψ)).trace := by
      rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, htrρ]
    have h2 : (E * vecMulVec Ψ (star Ψ)).trace - (E * vecMulVec Φ (star Φ)).trace =
        (b : ℂ) * (star ep ⬝ᵥ (E *ᵥ ep) - star em ⬝ᵥ (E *ᵥ em)) := by
      rw [← trace_sub, ← Matrix.mul_sub, hX, hW, Matrix.mul_smul, trace_smul, Matrix.mul_sub, trace_sub,
        trace_mul_proj, trace_mul_proj, smul_eq_mul]
    have h3 := congrArg Complex.re h2
    simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h3
    rw [h1]
    simp only [Complex.sub_re, Complex.one_re]
    linarith
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨vecMulVec ep (star ep), posSemidef_vecMulVec_self_star ep, proj_psd ep hpp, ?_⟩
    rw [hp_eq, vecMulVec_mulVec, vecMulVec_mulVec, hpp, hpm]
    simp [hpp]
  · rintro p ⟨E, hE, hE', rfl⟩
    rw [hp_eq]
    have b1 := effect_bounds E hE hE' ep hpp
    have b2 := effect_bounds E hE hE' em hmm
    have : b * ((star ep ⬝ᵥ (E *ᵥ ep)).re - (star em ⬝ᵥ (E *ᵥ em)).re) ≤ b := by
      have : (star ep ⬝ᵥ (E *ᵥ ep)).re - (star em ⬝ᵥ (E *ᵥ em)).re ≤ 1 := by linarith
      nlinarith
    linarith

end Helstrom

section TraceNorm

lemma toL_norm_one (f : J → ℂ) (hf : star f ⬝ᵥ f = 1) : ‖toL f‖ = 1 := by
  have h := toL_norm_sq f
  rw [hf, Complex.one_re] at h
  have h0 := norm_nonneg (toL f)
  nlinarith [sq_nonneg (‖toL f‖ - 1)]

noncomputable def opFG (f g : J → ℂ) : Hilbert J →L[ℂ] Hilbert J :=
  (innerSL ℂ (toL g)).smulRight (toL f) + (innerSL ℂ (toL f)).smulRight (toL g)

lemma opFG_apply (f g : J → ℂ) (z : Hilbert J) :
    opFG f g z = inner ℂ (toL g) z • toL f + inner ℂ (toL f) z • toL g := by
  simp [opFG, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

lemma opFG_hasSum (f g : J → ℂ) (z : Hilbert J) (i : J) :
    HasSum (fun j => (vecMulVec f (star g) + vecMulVec g (star f)) i j * (z : J → ℂ) j) ((opFG f g z : J → ℂ) i) := by
  convert hasSum_fintype (fun j => (vecMulVec f (star g) + vecMulVec g (star f)) i j * (z : J → ℂ) j) using 1
  rw [opFG_apply, inner_lp, inner_lp]
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, toL_apply,
    Matrix.add_apply, vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun j _ => by ring)

lemma opFG_norm (f g : J → ℂ) (hff : star f ⬝ᵥ f = 1) (hgg : star g ⬝ᵥ g = 1)
    (hfg : star f ⬝ᵥ g = 0) (hgf : star g ⬝ᵥ f = 0) : ‖opFG f g‖ ≤ 1 := by
  have hf1 := toL_norm_one f hff
  have hg1 := toL_norm_one g hgg
  have hon : Orthonormal ℂ ![toL f, toL g] := by
    rw [orthonormal_iff_ite]
    intro i j
    fin_cases i <;> fin_cases j <;> simp [toL_inner, hff, hgg, hfg, hgf, hf1, hg1]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun z => ?_)
  have hb := hon.sum_inner_products_le (s := Finset.univ) z
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hb
  rw [opFG_apply, one_mul]
  have hsq : ‖inner ℂ (toL g) z • toL f + inner ℂ (toL f) z • toL g‖ ^ 2 =
      ‖inner ℂ (toL g) z‖ ^ 2 + ‖inner ℂ (toL f) z‖ ^ 2 := by
    rw [@norm_add_sq ℂ, norm_smul, norm_smul, inner_smul_left, inner_smul_right, toL_inner, hfg]
    rw [hf1, hg1]; simp
  have : ‖inner ℂ (toL g) z • toL f + inner ℂ (toL f) z • toL g‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [hsq]; linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by norm_num)).mp this

lemma trace_WW (f g : J → ℂ) (hff : star f ⬝ᵥ f = 1) (hgg : star g ⬝ᵥ g = 1)
    (hfg : star f ⬝ᵥ g = 0) (hgf : star g ⬝ᵥ f = 0) :
    ((vecMulVec f (star g) + vecMulVec g (star f)) * (vecMulVec f (star g) + vecMulVec g (star f))).trace = 2 := by
  simp only [Matrix.add_mul, Matrix.mul_add, vecMulVec_mul_vecMulVec, hff, hgg, hfg, hgf, zero_smul, one_smul,
    trace_add, trace_vecMulVec, dotProduct_zero]
  rw [dotProduct_comm f, hff, dotProduct_comm g, hgg]; norm_num

noncomputable def lft (f g : J → ℂ) (b : ℝ) (n : ℕ) : Hilbert J :=
  if n = 0 then toL ((b : ℂ) • f) else if n = 1 then toL ((b : ℂ) • g) else 0
noncomputable def rgt (f g : J → ℂ) (n : ℕ) : Hilbert J :=
  if n = 0 then toL g else if n = 1 then toL f else 0

lemma lft_rgt_zero (f g : J → ℂ) (b : ℝ) (n : ℕ) (hn : n ∉ Finset.range 2) :
    ‖lft f g b n‖ * ‖rgt f g n‖ = 0 := by
  simp only [Finset.mem_range, not_lt] at hn
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [lft, h0, h1]

lemma coeff_zero (f g : J → ℂ) (b : ℝ) (i j : J) (n : ℕ) (hn : n ∉ Finset.range 2) :
    (lft f g b n : J → ℂ) i * star ((rgt f g n : J → ℂ) j) = 0 := by
  simp only [Finset.mem_range, not_lt] at hn
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  simp [lft, h0, h1]

noncomputable def twoExp (f g : J → ℂ) (b : ℝ) (X : Matrix J J ℂ)
    (hX : X = (b : ℂ) • (vecMulVec f (star g) + vecMulVec g (star f))) : NuclearExpansion X where
  left := lft f g b
  right := rgt f g
  summable := summable_of_ne_finset_zero (s := Finset.range 2) (fun n hn => lft_rgt_zero f g b n hn)
  coefficients := by
    intro i j
    rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => coeff_zero f g b i j n hn)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, lft, rgt, if_true,
      show (1 : ℕ) ≠ 0 by norm_num, if_false, toL_apply, Pi.smul_apply, smul_eq_mul, hX, Matrix.smul_apply,
      Matrix.add_apply, vecMulVec_apply, Pi.star_apply]
    ring

lemma traceSize_eq (f g : J → ℂ) (hff : star f ⬝ᵥ f = 1) (hgg : star g ⬝ᵥ g = 1)
    (hfg : star f ⬝ᵥ g = 0) (hgf : star g ⬝ᵥ f = 0) (b : ℝ) (hb : 0 ≤ b) (X : Matrix J J ℂ)
    (hX : X = (b : ℂ) • (vecMulVec f (star g) + vecMulVec g (star f))) :
    traceSize X = ENNReal.ofReal (2 * b) := by
  apply le_antisymm
  · refine (iInf_le _ (twoExp f g b X hX)).trans (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
    show ∑' n, ‖lft f g b n‖ * ‖rgt f g n‖ = 2 * b
    rw [tsum_eq_sum (s := Finset.range 2) (fun n hn => lft_rgt_zero f g b n hn)]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, lft, rgt, if_true,
      show (1 : ℕ) ≠ 0 by norm_num, if_false]
    rw [toL_norm_one f hff, toL_norm_one g hgg]
    have h1 : ‖toL ((b : ℂ) • f)‖ = b := by
      have : toL ((b : ℂ) • f) = (b : ℂ) • toL f := rfl
      rw [this, norm_smul, toL_norm_one f hff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb, mul_one]
    have h2 : ‖toL ((b : ℂ) • g)‖ = b := by
      have : toL ((b : ℂ) • g) = (b : ℂ) • toL g := rfl
      rw [this, norm_smul, toL_norm_one g hgg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb, mul_one]
    rw [h1, h2]; ring
  · refine le_iInf (fun e => ENNReal.ofReal_le_ofReal ?_)
    have hp := (BosonicLearn.effect_trace_pairing (vecMulVec f (star g) + vecMulVec g (star f)) (opFG f g)
      (opFG_hasSum f g) X e).2.2.2
    rw [tsum_fintype] at hp
    simp only [tsum_fintype] at hp
    have hlhs : ∑ i, ∑ j, (vecMulVec f (star g) + vecMulVec g (star f)) i j * X j i = (2 * b : ℂ) := by
      have : ∑ i, ∑ j, (vecMulVec f (star g) + vecMulVec g (star f)) i j * X j i =
          ((vecMulVec f (star g) + vecMulVec g (star f)) * X).trace := by
        simp [Matrix.trace, Matrix.mul_apply]
      rw [this, hX, Matrix.mul_smul, trace_smul, trace_WW f g hff hgg hfg hgf, smul_eq_mul]; ring
    rw [hlhs] at hp
    have hF := opFG_norm f g hff hgg hfg hgf
    have hbd : ∀ a, ‖inner ℂ (e.right a) (opFG f g (e.left a))‖ ≤ ‖e.left a‖ * ‖e.right a‖ := by
      intro a
      calc ‖inner ℂ (e.right a) (opFG f g (e.left a))‖ ≤ ‖e.right a‖ * ‖opFG f g (e.left a)‖ :=
            norm_inner_le_norm _ _
        _ ≤ ‖e.right a‖ * (‖opFG f g‖ * ‖e.left a‖) := by
            gcongr; exact (opFG f g).le_opNorm _
        _ ≤ ‖e.right a‖ * (1 * ‖e.left a‖) := by gcongr
        _ = ‖e.left a‖ * ‖e.right a‖ := by ring
    have hsum : Summable (fun a => ‖inner ℂ (e.right a) (opFG f g (e.left a))‖) :=
      Summable.of_nonneg_of_le (fun a => norm_nonneg _) hbd e.summable
    calc 2 * b = ‖(2 * b : ℂ)‖ := by
          rw [show (2 * b : ℂ) = ((2 * b : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (by linarith)]
      _ = ‖∑' a, inner ℂ (e.right a) (opFG f g (e.left a))‖ := by rw [hp]
      _ ≤ ∑' a, ‖inner ℂ (e.right a) (opFG f g (e.left a))‖ := norm_tsum_le_tsum_norm hsum
      _ ≤ ∑' a, ‖e.left a‖ * ‖e.right a‖ := hsum.tsum_le_tsum hbd e.summable

end TraceNorm

section Core

noncomputable def zeroExp : NuclearExpansion (0 : Matrix J J ℂ) where
  left := fun _ => 0
  right := fun _ => 0
  summable := by simp
  coefficients := by intro i j; simp

lemma traceSize_zero : traceSize (0 : Matrix J J ℂ) = 0 :=
  le_antisymm ((iInf_le _ zeroExp).trans (by simp [zeroExp])) bot_le

lemma core (Ψ Φ : J → ℂ) (hΨ : star Ψ ⬝ᵥ Ψ = 1) (hΦ : star Φ ⬝ᵥ Φ = 1) :
    (BosonicLearn.traceDist (vecMulVec Ψ (star Ψ)) (vecMulVec Φ (star Φ))).toReal =
        Real.sqrt (1 - ‖star Ψ ⬝ᵥ Φ‖ ^ 2) ∧
      sInf {p : ℝ | ∃ E : Matrix J J ℂ, E.PosSemidef ∧ (1 - E).PosSemidef ∧
        p = ((1 - E) * vecMulVec Ψ (star Ψ)).trace.re / 2 + (E * vecMulVec Φ (star Φ)).trace.re / 2} =
        (1 - Real.sqrt (1 - ‖star Ψ ⬝ᵥ Φ‖ ^ 2)) / 2 := by
  set z : ℂ := star Ψ ⬝ᵥ Φ with hz
  set a : ℝ := ‖z‖ with ha
  have ha0 : 0 ≤ a := norm_nonneg _
  have ha1 : a ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (toL Ψ) (toL Φ)
    rw [toL_inner, toL_norm_one Ψ hΨ, toL_norm_one Φ hΦ, mul_one] at h
    exact h
  set c : ℂ := if z = 0 then 1 else star z / (‖z‖ : ℂ) with hc
  have hcn : ‖c‖ = 1 := by
    rw [hc]; split_ifs with h
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hcc : star c * c = 1 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hcn]; norm_num
  set Φ' : J → ℂ := c • Φ with hΦ'
  have hΦ'1 : star Φ' ⬝ᵥ Φ' = 1 := by rw [hΦ', dot_smul_smul, hcc, one_mul, hΦ]
  have hΨΦ' : star Ψ ⬝ᵥ Φ' = (a : ℂ) := by
    rw [hΦ', dotProduct_smul, smul_eq_mul, ← hz, hc]
    split_ifs with h
    · rw [h, ha, h]; simp
    · have hz0 : (‖z‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr h
      rw [ha]
      field_simp
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
  have hσ : vecMulVec Φ' (star Φ') = vecMulVec Φ (star Φ) := by
    ext i j
    simp only [hΦ', vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul']
    calc c * Φ i * (star c * star (Φ j)) = (star c * c) * (Φ i * star (Φ j)) := by ring
      _ = Φ i * star (Φ j) := by rw [hcc, one_mul]
  rw [← hσ]
  rcases ha1.lt_or_eq with hlt | heq
  · have hff := f_norm Ψ Φ' a hΨ hΦ'1 hΨΦ' ha0 hlt
    have hgg := g_norm Ψ Φ' a hΨ hΦ'1 hΨΦ' ha0 hlt
    have hfg := fg_orth Ψ Φ' a hΨ hΦ'1 hΨΦ' ha0 hlt
    have hgf := gf_orth Ψ Φ' a hΨ hΦ'1 hΨΦ' ha0 hlt
    have hdec := decomp Ψ Φ' a hΨ hΦ'1 hΨΦ' ha0 hlt
    have hb0 : 0 ≤ Real.sqrt (1 - a ^ 2) := Real.sqrt_nonneg _
    refine ⟨?_, helstrom Ψ Φ' _ _ hΨ hff hgg hfg hgf _ hb0 hdec⟩
    unfold BosonicLearn.traceDist
    rw [traceSize_eq _ _ hff hgg hfg hgf _ hb0 _ hdec]
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal (by positivity)]
    simp
  · have hdiff : star (Ψ - Φ') ⬝ᵥ (Ψ - Φ') = 0 := by
      rw [dot_sub_sub, hΨ, hΦ'1, hΨΦ', star_dot_swap, hΨΦ', heq]; simp
    have hEq : Ψ = Φ' := sub_eq_zero.mp (dotProduct_star_self_eq_zero.mp hdiff)
    rw [← hEq, heq]
    norm_num
    refine ⟨?_, ?_⟩
    · unfold BosonicLearn.traceDist
      rw [sub_self, traceSize_zero]; simp
    · have htr : (vecMulVec Ψ (star Ψ)).trace = 1 := by rw [trace_vecMulVec, dotProduct_comm, hΨ]
      have hS : {p : ℝ | ∃ E : Matrix J J ℂ, E.PosSemidef ∧ (1 - E).PosSemidef ∧
          p = ((1 - E) * vecMulVec Ψ (star Ψ)).trace.re / 2 + (E * vecMulVec Ψ (star Ψ)).trace.re / 2} = {1 / 2} := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨E, -, -, rfl⟩
          rw [Matrix.sub_mul, Matrix.one_mul, trace_sub, htr]
          simp only [Complex.sub_re, Complex.one_re]; ring
        · rintro rfl
          refine ⟨0, PosSemidef.zero, by simpa using PosSemidef.one, ?_⟩
          simp [htr]
      rw [hS, csInf_singleton]

end Core

end EqA5

namespace EqA5

lemma tensorPow_rank_one {I : Type} [Fintype I] (n : ℕ) (ψ : I → ℂ) :
    WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ)) =
      vecMulVec (fun x : Fin n → I => ∏ k, ψ (x k)) (star (fun x : Fin n → I => ∏ k, ψ (x k))) := by
  ext x y
  simp only [WildeQIT.Schumacher.tensorPow, Matrix.of_apply, vecMulVec_apply, Pi.star_apply, star_prod,
    Finset.prod_mul_distrib]

lemma tensor_dot {I : Type} [Fintype I] [DecidableEq I] (n : ℕ) (ψ ϕ : I → ℂ) :
    star (fun x : Fin n → I => ∏ k, ψ (x k)) ⬝ᵥ (fun x : Fin n → I => ∏ k, ϕ (x k)) = (star ψ ⬝ᵥ ϕ) ^ n := by
  simp only [dotProduct, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => (Finset.univ : Finset I))
    (fun _ i => star (ψ i) * ϕ i)]
  simp

lemma exp_le_one_sub (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) : Real.exp (-(2 * t)) ≤ 1 - t := by
  have h := Real.add_one_le_exp (2 * t)
  have hpos : 0 < Real.exp (2 * t) := Real.exp_pos _
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ hpos]
  nlinarith

end EqA5

open EqA5 in
theorem solution {I : Type} [Fintype I] [DecidableEq I] (ψ ϕ : I → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hϕ : star ϕ ⬝ᵥ ϕ = 1) (ε : ℝ)
    (hε : ‖star ψ ⬝ᵥ ϕ‖ ^ 2 = 1 - ε ^ 2) (n : ℕ) :
    sInf {p : ℝ | ∃ E : Matrix (Fin n → I) (Fin n → I) ℂ, E.PosSemidef ∧ (1 - E).PosSemidef ∧
        p = ((1 - E) * WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ))).trace.re / 2 +
          (E * WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ϕ (star ϕ))).trace.re / 2} =
      (1 - (BosonicLearn.traceDist (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ)))
        (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ϕ (star ϕ)))).toReal) / 2 ∧
    (1 - (BosonicLearn.traceDist (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ψ (star ψ)))
        (WildeQIT.Schumacher.tensorPow n (Matrix.vecMulVec ϕ (star ϕ)))).toReal) / 2 =
      (1 - Real.sqrt (1 - (1 - ε ^ 2) ^ n)) / 2 ∧
    (1 - ε ^ 2) ^ n / 4 ≤ (1 - Real.sqrt (1 - (1 - ε ^ 2) ^ n)) / 2 ∧
    (ε ^ 2 ≤ 1 / 2 → Real.exp (-(2 * ε ^ 2 * n)) / 4 ≤ (1 - ε ^ 2) ^ n / 4) := by
  set Ψ : (Fin n → I) → ℂ := fun x => ∏ k, ψ (x k) with hΨdef
  set Φ : (Fin n → I) → ℂ := fun x => ∏ k, ϕ (x k) with hΦdef
  have hΨ1 : star Ψ ⬝ᵥ Ψ = 1 := by rw [tensor_dot, hψ, one_pow]
  have hΦ1 : star Φ ⬝ᵥ Φ = 1 := by rw [tensor_dot, hϕ, one_pow]
  have hdot : ‖star Ψ ⬝ᵥ Φ‖ ^ 2 = (1 - ε ^ 2) ^ n := by
    rw [tensor_dot, norm_pow, ← pow_mul, mul_comm, pow_mul, hε]
  rw [tensorPow_rank_one, tensorPow_rank_one]
  obtain ⟨hT, hS⟩ := core Ψ Φ hΨ1 hΦ1
  rw [hdot] at hT hS
  have hx0 : 0 ≤ 1 - ε ^ 2 := by rw [← hε]; positivity
  have hx1 : 1 - ε ^ 2 ≤ 1 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (toL ψ) (toL ϕ)
    rw [toL_inner, toL_norm_one ψ hψ, toL_norm_one ϕ hϕ, mul_one] at h
    rw [← hε]; nlinarith [norm_nonneg (star ψ ⬝ᵥ ϕ)]
  have hX0 : 0 ≤ (1 - ε ^ 2) ^ n := pow_nonneg hx0 n
  have hX1 : (1 - ε ^ 2) ^ n ≤ 1 := pow_le_one₀ hx0 hx1
  refine ⟨by rw [hS, hT], by rw [hT], ?_, ?_⟩
  · have hsq : Real.sqrt (1 - (1 - ε ^ 2) ^ n) ≤ 1 - (1 - ε ^ 2) ^ n / 2 := by
      rw [Real.sqrt_le_left (by linarith)]
      nlinarith
    linarith
  · intro hε2
    have hexp : Real.exp (-(2 * ε ^ 2 * n)) = (Real.exp (-(2 * ε ^ 2))) ^ n := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [hexp]
    have h1 := exp_le_one_sub (ε ^ 2) (sq_nonneg ε) hε2
    have h2 := pow_le_pow_left₀ (Real.exp_pos _).le h1 n
    linarith
