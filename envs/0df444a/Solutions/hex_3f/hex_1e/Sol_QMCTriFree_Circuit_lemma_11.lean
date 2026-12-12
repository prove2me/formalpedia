-- Prove2me | solution 1 for QMCTriFree.Circuit.lemma_11
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-12T14:17:45.079229+00:00
-- url     : https://prove2.me/submissions/4028e928-c3d9-4838-8d1f-a45e86eb122b

import Mathlib
import Definitions.hex_09.hex_21.Def_QMCTriFree_Circuit_Algorithm
noncomputable section

set_option autoImplicit false
open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
abbrev V := Fin 3 → ℝ
abbrev Mat := Matrix Bool Bool ℂ

lemma p_mul (x y : V) :
    pauliVec x * pauliVec y = ((x ⬝ᵥ y : ℝ) : ℂ) • (1 : Mat) + Complex.I • pauliVec (x ⨯₃ y) := by
  ext i j : 1
  cases i <;> cases j <;> apply Complex.ext <;>
    simp [pauliVec, pauli1, Fin.sum_univ_three, QAlgorithms.pauliX, QAlgorithms.pauliY,
      QAlgorithms.pauliZ, Matrix.mul_apply, cross_apply, vec3_dotProduct] <;> ring

lemma p_trace (x : V) : (pauliVec x).trace = 0 := by
  simp [pauliVec, pauli1, Fin.sum_univ_three, QAlgorithms.pauliX, QAlgorithms.pauliY,
    QAlgorithms.pauliZ, Matrix.trace, Matrix.diag]

lemma p_zero : pauliVec 0 = 0 := by simp [pauliVec]
lemma p_neg (x : V) : pauliVec (-x) = -pauliVec x := by
  simp [pauliVec, Finset.sum_neg_distrib]
lemma p_sq {x : V} (h : x ⬝ᵥ x = 1) : pauliVec x * pauliVec x = 1 := by
  simp [p_mul, h, p_zero]

lemma p_anti {x y : V} (h : x ⬝ᵥ y = 0) : pauliVec x * pauliVec y = -(pauliVec y * pauliVec x) := by
  rw [p_mul, p_mul, dotProduct_comm y x, h, ← cross_anticomm x y, p_neg]
  simp

lemma tr_p_mul (x y : V) :
    (pauliVec x * pauliVec y).trace = 2*((x ⬝ᵥ y : ℝ) : ℂ) := by
  simp [p_mul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, p_trace, smul_eq_mul, mul_comm]

lemma tr_rho (x : V) : (rho1 x).trace = 1 := by
  simp [rho1, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, p_trace]

lemma tr_p_rho (x y : V) :
    (pauliVec x * rho1 y).trace = ((x ⬝ᵥ y : ℝ) : ℂ) := by
  rw [rho1, Matrix.mul_smul, mul_add, mul_one, Matrix.trace_smul, Matrix.trace_add,
    p_trace, tr_p_mul, smul_eq_mul]
  ring

lemma trivial_phase {u m : V} (hm : m ⬝ᵥ m = 1) (h : m ⬝ᵥ u = 0) :
    (rho1 u * pauliVec m).trace = 0 ∧ pauliVec m * rho1 u * pauliVec m = rho1 (-u) := by
  constructor
  · rw [Matrix.trace_mul_comm, tr_p_rho, h, Complex.ofReal_zero]
  rw [rho1, rho1, Matrix.mul_smul, Matrix.smul_mul, mul_add, mul_one, p_anti h, add_mul,
    p_sq hm, neg_mul, mul_assoc, p_sq hm, mul_one, p_neg]

def amp (u v m n : V) := (rho1 u * pauliVec n * rho1 v * pauliVec m).trace

def L (u m n : V) := (u ⨯₃ m) ⬝ᵥ n
def B (u v m n : V) := m ⬝ᵥ n - (u ⨯₃ m) ⬝ᵥ (v ⨯₃ n)

lemma p_rho {u m : V} (h : m ⬝ᵥ u = 0) :
    pauliVec m * rho1 u = (1/2 : ℂ) • (pauliVec m - Complex.I • pauliVec (u ⨯₃ m)) := by
  rw [rho1, Matrix.mul_smul, mul_add, mul_one, p_mul, h, ← cross_anticomm u m, p_neg]
  simp [sub_eq_add_neg]

lemma amp_calc {u v m n : V} (h : m ⬝ᵥ u = 0) (k : n ⬝ᵥ v = 0) :
    amp u v m n = (B u v m n : ℂ)/2 -
      Complex.I * (((L u m n : ℂ) + L v n m)/2) := by
  unfold amp
  rw [Matrix.trace_mul_comm, ← mul_assoc, ← mul_assoc, mul_assoc (pauliVec m * rho1 u),
    p_rho h, p_rho k, Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, mul_sub]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sub,
    tr_p_mul, B, L, Complex.ofReal_sub, dotProduct_comm m (v ⨯₃ n)]
  apply Complex.ext <;> simp <;> ring

lemma amp_im {u v m n : V} (h : m ⬝ᵥ u = 0) (k : n ⬝ᵥ v = 0) :
    (amp u v m n).im = -(L u m n + L v n m)/2 := by
  rw [amp_calc h k]; simp; ring

lemma frame {u m : V} (hu : u ⬝ᵥ u = 1) (hm : m ⬝ᵥ m = 1) (h : m ⬝ᵥ u = 0) (x : V) :
    (u ⬝ᵥ x)^2 + (m ⬝ᵥ x)^2 + ((u ⨯₃ m) ⬝ᵥ x)^2 = x ⬝ᵥ x := by
  have e := cross_dot_cross (u ⨯₃ m) x (u ⨯₃ m) x
  rw [cross_cross_eq_smul_sub_smul, cross_dot_cross, hu, hm, dotProduct_comm u m, h,
    dotProduct_comm x (u ⨯₃ m)] at e
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, smul_dotProduct,
    smul_dotProduct, smul_dotProduct, dotProduct_smul, dotProduct_smul, dotProduct_smul,
    dotProduct_smul, hu, hm, h, dotProduct_comm u m, h] at e
  simp only [smul_eq_mul] at e
  nlinarith

lemma amp_norm {u v m n : V} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1)
    (hm : m ⬝ᵥ m = 1) (hn : n ⬝ᵥ n = 1) (h : m ⬝ᵥ u = 0) (k : n ⬝ᵥ v = 0) :
    ‖amp u v m n‖ = 1/2 * (1-u ⬝ᵥ v) := by
  have ea : m ⨯₃ (u ⨯₃ m) = u := by simp [cross_cross_eq_smul_sub_smul', hm, dotProduct_comm u m, h]
  have eb : n ⨯₃ (v ⨯₃ n) = v := by simp [cross_cross_eq_smul_sub_smul', hn, dotProduct_comm v n, k]
  have ec := cross_dot_cross m (u ⨯₃ m) n (v ⨯₃ n)
  rw [ea, eb] at ec
  have f1 := frame hu hm h n
  have f2 := frame hu hm h (v ⨯₃ n)
  have f3 := frame hv hn k u
  rw [cross_dot_cross v n v n, hv, hn, k] at f2
  rw [dotProduct_comm v u, dotProduct_comm n u, dotProduct_comm (v ⨯₃ n) u] at f3
  have hle : u ⬝ᵥ v ≤ 1 := by nlinarith [sq_nonneg (u ⬝ᵥ n), sq_nonneg (u ⬝ᵥ (v ⨯₃ n))]
  apply (pow_left_inj₀ (norm_nonneg _) (by linarith : 0 ≤ 1/2 * (1-u ⬝ᵥ v)) two_ne_zero).mp
  rw [Complex.sq_norm, Complex.normSq_apply, amp_calc h k]
  simp [B, L, dotProduct_comm (v ⨯₃ n) m]
  nlinarith

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri
lemma gauss_dot {d : ℕ} {u : Fin d → ℝ} (hu : u ≠ 0) :
    ∀ᵐ x ∂(gaussVec d), x ⬝ᵥ u ≠ 0 := by
  let U : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 u
  let L := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) U
  have hU : U ≠ 0 := by intro h; exact hu (congrArg WithLp.ofLp h)
  have hL : L ≠ 0 := by simpa [L] using hU
  have hh : MeasurePreserving (WithLp.toLp 2) (gaussVec d) (stdGaussian (EuclideanSpace ℝ (Fin d))) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have he : (stdGaussian (EuclideanSpace ℝ (Fin d))).map L =
      gaussianReal 0 (‖L‖^2).toNNReal := by
    rw [IsGaussian.map_eq_gaussianReal, variance_dual_stdGaussian, integral_strongDual_stdGaussian]
  have hae : ∀ᵐ x ∂(stdGaussian (EuclideanSpace ℝ (Fin d))), L x ≠ 0 := by
    rw [ae_iff]
    simp only [not_not]
    change stdGaussian _ (L ⁻¹' ({0} : Set ℝ)) = 0
    rw [← Measure.map_apply L.continuous.measurable (measurableSet_singleton _), he]
    apply gaussianReal_absolutelyContinuous _ _ (measure_singleton _)
    exact (Real.toNNReal_pos.mpr (by positivity)).ne'
  filter_upwards [hh.quasiMeasurePreserving.ae hae] with x hx
  simpa [L, U, EuclideanSpace.inner_eq_star_dotProduct] using hx

def perp (u g : V) := g - (g ⬝ᵥ u) • u

lemma perp_orth {u : V} (hu : u ⬝ᵥ u = 1) (g : V) : perp u g ⬝ᵥ u = 0 := by
  simp [perp, sub_dotProduct, smul_dotProduct, hu]

lemma perp_ne {u : V} (hu : u ⬝ᵥ u = 1) :
    ∀ᵐ g ∂(gaussVec 3), perp u g ≠ 0 := by
  have h : ∃ x, perp u x ≠ 0 := by
    by_contra! h
    have hh (i : Fin 3) : (1:ℝ) = u i * u i := by
      have hi := congrFun (sub_eq_zero.mp (h (Pi.single i 1))) i
      simpa [Pi.single_apply, dotProduct] using hi
    rw [vec3_dotProduct, ← hh, ← hh, ← hh] at hu
    norm_num at hu
  obtain ⟨x, hx⟩ := h
  filter_upwards [gauss_dot hx] with g hg
  intro he
  apply hg
  calc
    _ = ((g ⬝ᵥ u) • u) ⬝ᵥ perp u x := congrArg (· ⬝ᵥ perp u x) (sub_eq_zero.mp he)
    _ = 0 := by rw [smul_dotProduct, dotProduct_comm u (perp u x), perp_orth hu, smul_zero]

lemma normal_unit {x : V} (hx : x ≠ 0) :
    QMCTriFree.Circuit.normalize x ⬝ᵥ QMCTriFree.Circuit.normalize x = 1 := by
  have hp : 0 < x ⬝ᵥ x := lt_of_le_of_ne
    (Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
  rw [QMCTriFree.Circuit.normalize, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']

variable {n : ℕ}
lemma equator_orth {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (g : Fin n → V) (i : Fin n) : equator v g i ⬝ᵥ v i = 0 := by
  change QMCTriFree.Circuit.normalize (perp (v i) (g i)) ⬝ᵥ v i = 0
  rw [QMCTriFree.Circuit.normalize, smul_dotProduct, perp_orth (hv i), smul_zero]

instance instGaussG (n : ℕ) : IsProbabilityMeasure (gaussG n) := by
  unfold gaussG gaussVec; infer_instance

lemma equator_unit {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) :
    ∀ᵐ g ∂(gaussG n), ∀ i, equator v g i ⬝ᵥ equator v g i = 1 := by
  rw [ae_all_iff]
  intro i
  have : IsProbabilityMeasure (gaussVec 3) := by unfold gaussVec; infer_instance
  filter_upwards [(measurePreserving_eval (fun _ : Fin n => gaussVec 3) i).quasiMeasurePreserving.ae (perp_ne (hv i))]
    with g hg
  exact normal_unit hg
end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory
namespace QTri

def tilt (u : V) (t : ℝ) (x : V) := Real.cos t • x + Real.sin t • (u ⨯₃ x)
def rot (u : V) (t : ℝ) (x : V) :=
  tilt u t x + ((1-Real.cos t)*(x ⬝ᵥ u)) • u

lemma tilt_norm {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) :
    tilt u t x ⬝ᵥ tilt u t x = x ⬝ᵥ x - (Real.sin t)^2*(x ⬝ᵥ u)^2 := by
  simp only [tilt, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dot_cross_self, dotProduct_comm (u ⨯₃ x) x, cross_dot_cross, hu, smul_eq_mul, dotProduct_comm u x]
  linear_combination (x ⬝ᵥ x) * Real.sin_sq_add_cos_sq t

lemma tilt_dot (u : V) (t : ℝ) (x : V) : tilt u t x ⬝ᵥ u = Real.cos t*(x ⬝ᵥ u) := by
  simp only [tilt, add_dotProduct, smul_dotProduct, dotProduct_comm (u ⨯₃ x) u, dot_self_cross,
    smul_eq_mul, mul_zero, add_zero]

lemma rot_dot {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) : rot u t x ⬝ᵥ u = x ⬝ᵥ u := by
  rw [rot, add_dotProduct, smul_dotProduct, smul_eq_mul, hu, tilt_dot]; ring

lemma rot_norm {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) :
    rot u t x ⬝ᵥ rot u t x = x ⬝ᵥ x := by
  simp only [rot, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
    dotProduct_comm u (tilt u t x), tilt_dot, tilt_norm hu, hu, smul_eq_mul]
  linear_combination -(x ⬝ᵥ u)^2 * Real.sin_sq_add_cos_sq t

abbrev E3 := EuclideanSpace ℝ (Fin 3)

def rotIso {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) : E3 →ₗᵢ[ℝ] E3 where
  toFun x := WithLp.toLp 2 (rot u t x.ofLp)
  map_add' x y := by
    simp only [rot, tilt, WithLp.ofLp_add, map_add, smul_add, add_dotProduct, mul_add, add_smul,
      WithLp.toLp_add]
    abel
  map_smul' a x := by
    simp only [rot, tilt, WithLp.ofLp_smul, map_smul, smul_dotProduct, smul_eq_mul,
      RingHom.id_apply, smul_add, ← WithLp.toLp_smul, smul_smul]
    simp [mul_assoc, mul_comm]
  norm_map' x := by
    apply (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, star_trivial]
    exact rot_norm hu t x.ofLp

lemma rot_preserve {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) :
    MeasurePreserving (rot u t) (gaussVec 3) (gaussVec 3) := by
  let f := (rotIso hu t).toLinearIsometryEquiv rfl
  have h1 : MeasurePreserving (WithLp.toLp 2) (gaussVec 3) (stdGaussian E3) :=
    ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  have h2 : MeasurePreserving f (stdGaussian E3) (stdGaussian E3) :=
    ⟨f.continuous.measurable, stdGaussian_map f⟩
  have h3 : MeasurePreserving (WithLp.ofLp : E3 → V) (stdGaussian E3) (gaussVec 3) := by
    refine ⟨by fun_prop, ?_⟩
    rw [← h1.map_eq, Measure.map_map (by fun_prop) h1.measurable]
    exact Measure.map_id
  exact h3.comp (h2.comp h1)

lemma rot_perp {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) :
    perp u (rot u t x) = tilt u t (perp u x) := by
  unfold perp
  rw [rot_dot hu]
  simp only [rot, tilt, map_sub, map_smul, cross_self, smul_zero, sub_zero, smul_sub,
    smul_smul, sub_mul, one_mul, sub_smul]
  abel

lemma rot_equator {u : V} (hu : u ⬝ᵥ u = 1) (t : ℝ) (x : V) :
    QMCTriFree.Circuit.normalize (perp u (rot u t x)) =
      tilt u t (QMCTriFree.Circuit.normalize (perp u x)) := by
  rw [rot_perp hu, QMCTriFree.Circuit.normalize, tilt_norm hu, perp_orth hu]
  simp only [QMCTriFree.Circuit.normalize, tilt, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_mul, sub_zero, map_smul, smul_add, smul_smul, mul_comm]

lemma tilt_cross {u m : V} (hu : u ⬝ᵥ u = 1) (hm : m ⬝ᵥ u = 0) (t : ℝ) :
    u ⨯₃ tilt u t m = Real.cos t • (u ⨯₃ m) - Real.sin t • m := by
  simp [tilt, map_add, map_smul, cross_cross_eq_smul_sub_smul', hu,
    dotProduct_comm u m, hm, sub_eq_add_neg]

lemma amp_tilt {u v m n : V} (hu : u ⬝ᵥ u = 1) (h : m ⬝ᵥ u = 0) (k : n ⬝ᵥ v = 0) (t : ℝ) :
    amp u v (tilt u t m) n = Complex.exp ((t:ℂ)*Complex.I) * amp u v m n := by
  have he : tilt u t m ⬝ᵥ u = 0 := by rw [tilt_dot,h,mul_zero]
  rw [amp_calc he k, amp_calc h k, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  unfold B L
  rw [tilt_cross hu h]
  simp only [tilt, sub_dotProduct, add_dotProduct, smul_dotProduct, dotProduct_add,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (v ⨯₃ n) m, dotProduct_comm (v ⨯₃ n) (u ⨯₃ m)]
  apply Complex.ext <;> simp <;> ring

lemma amp_symm (u v m n : V) : amp u v m n = amp v u n m := by
  unfold amp
  rw [mul_assoc (rho1 u * _), Matrix.trace_mul_comm, ← mul_assoc]

variable {n : ℕ}
def spin (v : Fin n → V) (t : Fin n → ℝ) (g : Fin n → V) (i : Fin n) := rot (v i) (t i) (g i)

lemma spin_preserve {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) (t : Fin n → ℝ) :
    MeasurePreserving (spin v t) (gaussG n) (gaussG n) := by
  have hi : IsProbabilityMeasure (gaussVec 3) := by unfold gaussVec; infer_instance
  have h (i : Fin n) := rot_preserve (hv i) (t i)
  have hi' (i : Fin n) : IsProbabilityMeasure ((gaussVec 3).map (rot (v i) (t i))) :=
    (h i).map_eq.symm ▸ hi
  exact ⟨measurable_pi_lambda _ (fun i => (h i).measurable.comp (measurable_pi_apply i)),
    (Measure.pi_map_pi (μ := fun _ : Fin n => gaussVec 3)
      (f := fun i => rot (v i) (t i)) (fun i => (h i).measurable.aemeasurable)).trans
      (congrArg Measure.pi (funext fun i => (h i).map_eq))⟩

lemma spin_equator {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (t : Fin n → ℝ) (g : Fin n → V) (i : Fin n) :
    equator v (spin v t g) i = tilt (v i) (t i) (equator v g i) :=
  rot_equator (hv i) (t i) (g i)

lemma spin_amp {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1)
    (t : Fin n → ℝ) (g : Fin n → V) (i j : Fin n) :
    zval v (equator v (spin v t g)) i j =
      Complex.exp (((t i+t j : ℝ) : ℂ)*Complex.I) * zval v (equator v g) i j := by
  change amp _ _ _ _ = _ * amp _ _ _ _
  rw [spin_equator hv _ _ i, amp_tilt (hv i) (equator_orth hv _ _) (equator_orth hv _ _),
    amp_symm, spin_equator hv _ _ j, amp_tilt (hv j) (equator_orth hv _ _) (equator_orth hv _ _),
    amp_symm, Complex.ofReal_add, add_mul, Complex.exp_add, mul_assoc]

end QTri

open QMCTriFree.Circuit QMCProduct.HalfApprox Matrix ProbabilityTheory MeasureTheory Set
open scoped Real
namespace QTri

local instance factPi : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

abbrev C := AddCircle (2*π)
def phase (z : ℂ) := π-z.arg
def ang (z : ℂ) : C := (phase z : ℝ)
def coord (x : C) := (AddCircle.measurableEquivIco (2*π) 0 x : ℝ)

lemma phase_mem (z : ℂ) : phase z ∈ Ico 0 (0+2*π) := by
  unfold phase
  constructor <;> linarith [Complex.arg_le_pi z, Complex.neg_pi_lt_arg z]

lemma coord_meas : Measurable coord :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2*π) 0).measurable

lemma coord_mk {x : ℝ} (hx : x ∈ Ico 0 (0+2*π)) : coord ↑x = x :=
  congrArg Subtype.val (AddCircle.equivIco_coe_eq hx)

lemma ang_meas : Measurable ang := by
  exact AddCircle.measurable_mk'.comp (measurable_const.sub Complex.measurable_arg)

lemma ang_exp {z : ℂ} (hz : z ≠ 0) (t : ℝ) :
    ang (Complex.exp (((-t:ℝ):ℂ)*Complex.I) * z) = (t : C) + ang z := by
  change ((π-Complex.arg (Complex.exp (((-t:ℝ):ℂ)*Complex.I) * z) : ℝ) : Real.Angle) =
    (t : Real.Angle) + ((π-z.arg : ℝ) : Real.Angle)
  rw [Real.Angle.coe_sub, Complex.arg_mul_coe_angle (Complex.exp_ne_zero _) hz,
    Complex.arg_exp_mul_I, Real.Angle.coe_toIocMod, Real.Angle.coe_sub, Real.Angle.coe_neg]
  abel

lemma coord_vol : (volume : Measure C).map coord = volume.restrict (Ico 0 (2*π)) := by
  have he : MeasurePreserving (fun x : ℝ => (x:C))
      (volume.restrict (Ico 0 (2*π))) volume := by
    rw [Measure.restrict_congr_set Ico_ae_eq_Ioc]
    simpa only [zero_add] using AddCircle.measurePreserving_mk (2*π) 0
  rw [← he.map_eq, Measure.map_map coord_meas he.measurable]
  apply Eq.trans _ Measure.map_id
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
  exact coord_mk (by simpa using hx)

lemma haar (μ : Measure C) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant] :
    μ = ENNReal.ofReal (1/(2*π)) • (volume : Measure C) := by
  rw [Measure.addHaarMeasure_unique μ ⊤,
    Measure.addHaarMeasure_unique (volume : Measure C) ⊤, TopologicalSpace.PositiveCompacts.coe_top,
    measure_univ, AddCircle.measure_univ, smul_smul, ← ENNReal.ofReal_mul (by positivity),
    one_div, inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one]

variable {n : ℕ}

lemma amp_meas (v : Fin n → V) (i j : Fin n) :
    Measurable (fun g => zval v (equator v g) i j) := by
  unfold zval pauliVec equator QMCTriFree.Circuit.normalize dotProduct Matrix.trace Matrix.diag
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
  fun_prop

lemma amp_ne {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) {i j : Fin n} (hne : v i ≠ v j) :
    ∀ᵐ g ∂(gaussG n), zval v (equator v g) i j ≠ 0 := by
  filter_upwards [equator_unit hv] with g hg
  intro he
  have hn := amp_norm (hv i) (hv j) (hg i) (hg j) (equator_orth hv g i) (equator_orth hv g j)
  change zval v (equator v g) i j = 0 at he
  change amp _ _ _ _ = 0 at he
  rw [he, norm_zero] at hn
  apply hne
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, hv, hv, dotProduct_comm (v j) (v i)]
  linarith

lemma phase_law {v : Fin n → V} (hv : ∀ i, v i ⬝ᵥ v i = 1) (i j : Fin n)
    (hij : i ≠ j) (hne : v i ≠ v j) :
    Measure.map (fun g => Real.pi - Complex.arg (zval v (equator v g) i j)) (gaussG n) =
      ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Set.Ico 0 (2 * Real.pi)) := by
  let Z := fun g => zval v (equator v g) i j
  let f := ang ∘ Z
  have hf : Measurable f := ang_meas.comp (amp_meas v i j)
  let μ := (gaussG n).map f
  have hp : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hf.aemeasurable
  have hi : μ.IsAddLeftInvariant := by
    constructor
    intro θ
    obtain ⟨t, rfl⟩ : ∃ t : ℝ, (t : C) = θ := QuotientAddGroup.mk_surjective θ
    let a := fun k => if k = i then -t else 0
    have hs := spin_preserve hv a
    unfold μ
    rw [Measure.map_map (by fun_prop) hf]
    calc
      _ = (gaussG n).map (f ∘ spin v a) := by
        apply Measure.map_congr
        filter_upwards [amp_ne hv hne] with g hg
        simp only [f, Z, Function.comp_apply, spin_amp hv, a, hij.symm, ↓reduceIte, add_zero]
        exact (ang_exp hg t).symm
      _ = _ := by rw [← Measure.map_map hf hs.measurable, hs.map_eq]
  have he : (fun g => π - Complex.arg (zval v (equator v g) i j)) = coord ∘ f := by
    funext g
    exact (coord_mk (phase_mem (Z g))).symm
  rw [he, ← Measure.map_map coord_meas hf]
  change μ.map coord = _
  rw [haar μ, Measure.map_smul, coord_vol]

end QTri

open MeasureTheory Matrix QMCTriFree.Circuit

theorem solution :
    (∀ (u m : Fin 3 → ℝ), u ⬝ᵥ u = 1 → m ⬝ᵥ m = 1 → m ⬝ᵥ u = 0 →
      (rho1 u * pauliVec m).trace = 0 ∧
      pauliVec m * rho1 u * pauliVec m = rho1 (-u)) ∧
    (∀ {n : ℕ} (v : Fin n → Fin 3 → ℝ), (∀ k, v k ⬝ᵥ v k = 1) →
      ∀ i j : Fin n, i ≠ j → v i ≠ v j →
        Measure.map (fun g => Real.pi - Complex.arg (zval v (equator v g) i j)) (gaussG n) =
          ENNReal.ofReal (1 / (2 * Real.pi)) • volume.restrict (Set.Ico 0 (2 * Real.pi))) :=
  ⟨fun _ _ _ hm h => QTri.trivial_phase hm h,
    fun _ hv i j hij hne => QTri.phase_law hv i j hij hne⟩
