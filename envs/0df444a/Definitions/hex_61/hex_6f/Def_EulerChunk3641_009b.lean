-- Prove2me | Definitions.hex_61.hex_6f.Def_EulerChunk3641_009b
-- name    : EulerChunk3641_009b
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T07:29:21.317093+00:00
-- url     : https://prove2.me/theorems/616fc686-29c9-5e1b-a495-2d147c648545
-- title:
--   Euler blowup chunk 009b (#3641)
-- statement:
--   Chunk 009b of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Definitions.hex_52.hex_28.Def_EulerChunk3641_001
import Definitions.hex_2c.hex_86.Def_EulerChunk3641_002
import Definitions.hex_4e.hex_20.Def_EulerChunk3641_003
import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Definitions.hex_c6.hex_ee.Def_EulerChunk3641_007
import Definitions.hex_52.hex_90.Def_EulerChunk3641_007b
import Definitions.hex_a3.hex_ab.Def_EulerChunk3641_007c
import Definitions.hex_dd.hex_70.Def_EulerChunk3641_007c2
import Definitions.hex_1c.hex_81.Def_EulerChunk3641_007c3
import Definitions.hex_a5.hex_3d.Def_EulerChunk3641_007d
import Definitions.hex_6f.hex_46.Def_EulerChunk3641_008
import Definitions.hex_cd.hex_85.Def_EulerChunk3641_008c
import Definitions.hex_d1.hex_d9.Def_EulerChunk3641_008d
import Definitions.hex_3d.hex_16.Def_EulerChunk3641_008e
import Definitions.hex_51.hex_c7.Def_EulerChunk3641_008ex
import Definitions.hex_56.hex_e0.Def_EulerChunk3641_008f
import Definitions.hex_76.hex_03.Def_EulerChunk3641_008g
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul

import Definitions.hex_c3.hex_f4.Def_EulerChunk3641_009
section EulerChunkUnit

/-! Same-radius operations on literal fixed-base ordered derivative blocks. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap EulerGevrey
open scoped ContDiff

variable {P E F G ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [Fintype ι]

theorem block_smul_le (directions : ι → P) (q : ℕ)
    (a : ℝ) (f : P → E) (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : P) :
    block directions q (fun y => a • f y) n x ≤ |a| *block directions q f n x := by
  let L : E →L[ℝ] E := a • ContinuousLinearMap.id ℝ E
  have hL : ‖L‖ ≤ |a| := by
    apply opNorm_le_bound _ (abs_nonneg a)
    intro v
    simp only [L, smul_apply, id_apply, norm_smul, Real.norm_eq_abs, le_refl]
  exact (block_comp_clm_le directions q L f hf n x).trans
    (mul_le_mul_of_nonneg_right hL (block_nonneg directions q f n x))

theorem block_smul_gevrey (directions : ι → P) (q : ℕ)
    (a : ℝ) (f : P → E) (hf : ContDiff ℝ ∞ f)
    (R C : ℝ) (d : ℕ) (hb : ∀ n x, block directions q f n x ≤ C*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (fun y => a • f y) n x ≤ (|a| *C)*majorant R d n :=
  (block_smul_le directions q a f hf n x).trans
    (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg a))

theorem block_sub_gevrey (directions : ι → P) (q : ℕ)
    (f g : P → E) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (R C D : ℝ) (d : ℕ)
    (hb : ∀ n x, block directions q f n x ≤ C*majorant R d n)
    (hc : ∀ n x, block directions q g n x ≤ D*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (f-g) n x ≤ (C+D)*majorant R d n :=
  (block_sub_le directions q f g hf hg n x).trans
    (by simpa only [add_mul] using add_le_add (hb n x) (hc n x))

/-- The acceleration right side has the same fixed base order and external
radius as its given velocity and forcing. Only coefficient blocks enter its
explicit amplitude. -/
theorem block_acceleration_forcing_gevrey (directions : ι → P) (q : ℕ)
    (A : P → E →L[ℝ] F) (B : P → G →L[ℝ] E) (f : P → E) (v : P → G)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hf : ContDiff ℝ ∞ f) (hv : ContDiff ℝ ∞ v)
    (Rc R CA CB Cf Cv : ℝ) (hRc : 0 ≤ Rc) (hRcR : Rc ≤ R)
    (hCA : 0 ≤ CA) (hCB : 0 ≤ CB) (hCf : 0 ≤ Cf) (hCv : 0 ≤ Cv)
    (hbA : ∀ n x, coefficientBlock directions q A n x ≤ CA*majorant Rc 0 n)
    (hbB : ∀ n x, coefficientBlock directions q B n x ≤ CB*majorant Rc 0 n)
    (d : ℕ)
    (hbf : ∀ n x, block directions q f n x ≤ Cf*majorant R d n)
    (hbv : ∀ n x, block directions q v n x ≤ Cv*majorant R d n)
    (n : ℕ) (x : P) :
    block directions q (fun y => A y (f y-(2 : ℝ) • B y (v y))) n x ≤
      (3*CA*(Cf+6*CB*Cv))*majorant R d n := by
  have hb := block_clm_apply_gevrey directions q B v hB hv
    Rc R CB Cv hRc hRcR hCB hCv hbB d hbv
  have hsb (k y) : block directions q (fun z => (2 : ℝ) • B z (v z)) k y ≤
      (6*CB*Cv)*majorant R d k := by
    have h := block_smul_gevrey directions q 2 (fun z => B z (v z)) (hB.clm_apply hv)
      R (3*CB*Cv) d hb k y
    norm_num only [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
    convert h using 1
    ring
  have hg := block_sub_gevrey directions q f (fun z => (2 : ℝ) • B z (v z)) hf
    ((hB.clm_apply hv).const_smul 2) R Cf (6*CB*Cv) d hbf hsb
  exact block_clm_apply_gevrey directions q A (fun z => f z-(2 : ℝ) • B z (v z)) hA
    (hf.sub ((hB.clm_apply hv).const_smul 2)) Rc R CA (Cf+6*CB*Cv) hRc hRcR hCA
    (by positivity) hbA d hg n x

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Scalar normalization preserves the external word radius and fixed Sobolev order. -/

noncomputable section

namespace EulerParameterWordGevrey

open EulerGevrey
open scoped ContDiff

variable {P E ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

@[simp] theorem block_zero_function (directions : ι → P) (q n : ℕ) (x : P) :
    block directions q (fun _ : P => (0 : E)) n x = 0 := by
  have h := block_smul_le directions q (0 : ℝ) (fun _ : P => (0 : E)) contDiff_const n x
  have hl : block directions q (fun _ : P => (0 : E)) n x ≤ 0 := by
    simpa only [zero_smul, abs_zero, zero_mul] using h
  exact le_antisymm hl (block_nonneg directions q _ n x)

/-- Normalize a positive scalar envelope without changing R, d, or q. -/
theorem block_normalize_bound (directions : ι → P) (q : ℕ)
    (f : P → E) (hf : ContDiff ℝ ∞ f) (A : ℝ) (hA : 0 < A)
    (R C : ℝ) (d n : ℕ) (x : P)
    (hb : block directions q f n x ≤ A*(C*majorant R d n)) :
    block directions q (fun y => A⁻¹ • f y) n x ≤ C*majorant R d n := by
  have hs := block_smul_le directions q A⁻¹ f hf n x
  rw [abs_of_pos (inv_pos.mpr hA)] at hs
  calc
    _ ≤ A⁻¹*(A*(C*majorant R d n)) :=
      hs.trans (mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hA.le))
    _ = C*majorant R d n := by rw [← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

/-- Restore the same scalar envelope after estimating a normalized actual solution. -/
theorem block_restore_bound (directions : ι → P) (q : ℕ)
    (f g : P → E) (hf : ContDiff ℝ ∞ f) (A : ℝ) (hA : 0 ≤ A)
    (he : ∀ y, g y = A • f y) (R C : ℝ) (d n : ℕ) (x : P)
    (hb : block directions q f n x ≤ C*majorant R d n) :
    block directions q g n x ≤ A*(C*majorant R d n) := by
  have heq : g = fun y => A • f y := funext he
  rw [heq]
  have hs := block_smul_le directions q A f hf n x
  rw [abs_of_nonneg hA] at hs
  exact hs.trans (mul_le_mul_of_nonneg_left hb hA)

/-- A vanishing zeroth external block forces the actual value to vanish. -/
theorem value_zero_of_block_zero_bound (directions : ι → P) (q : ℕ)
    (f : P → E) (x : P) (h : block directions q f 0 x ≤ 0) : f x = 0 := by
  rw [block_zero] at h
  exact norm_eq_zero.mp (le_antisymm ((norm_le_baseSize directions q f x).trans h) (norm_nonneg _))

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Finite sums preserve genuine fixed-Sobolev external-word estimates. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap Finset
open scoped ContDiff

variable {P E ι κ : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]

theorem block_finset_sum_le (directions : ι → P) (q : ℕ) (s : Finset κ) (f : κ → P → E)
    (hf : ∀ k ∈ s, ContDiff ℝ ∞ (f k)) (n : ℕ) (x : P) :
    block directions q (∑ k ∈ s, f k) n x ≤ ∑ k ∈ s, block directions q (f k) n x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    change block directions q (fun _ : P => (0 : E)) n x ≤ 0
    rw [block_zero_function]
  | @insert k s hks ih =>
    rw [sum_insert hks, sum_insert hks]
    have hs : ContDiff ℝ ∞ (∑ j ∈ s, f j) := by
      have he : (∑ j ∈ s, f j) = fun y => ∑ j ∈ s, f j y := by
        funext y
        exact Finset.sum_apply y s f
      rw [he]
      exact ContDiff.sum (fun j hj => hf j (mem_insert_of_mem hj))
    exact (block_add_le directions q (f k) (∑ j ∈ s, f j)
      (hf k (mem_insert_self k s)) hs n x).trans
      (add_le_add (le_refl _) (ih (fun j hj => hf j (mem_insert_of_mem hj))))

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal spatial advection of smooth continuous cylinder paths, with unchanged word radius. -/

noncomputable section

namespace EulerCylinderPathProduct

open Set MeasureTheory ContinuousLinearMap Finset EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerCylinderSobolev
  EulerParameterWordGevrey EulerGevrey EulerMetricTransport EulerLiftedWeakDerivative
open scoped ContDiff

theorem sum_spatial_components (u : Space) :
    (∑ i : Fin 3, component i u • standardDirection i.succ) = (u,0) := by
  have h := congrArg (ContinuousLinearMap.inl ℝ Space ℝ) (sum_components u)
  simpa only [map_sum, map_smul, standardDirection_succ, basisVector, inl_apply] using h

theorem spatial_advection_components (D : LiftTangent →L[ℝ] Space) (u : Space) :
    (∑ i : Fin 3, component i u • D (standardDirection i.succ)) = D (u,0) := by
  simpa only [map_sum, map_smul] using congrArg D (sum_spatial_components u)

variable (P : ℝ) [Fact (0 < P)] {K : Type*} [TopologicalSpace K] [CompactSpace K]
  (p q : C(K,LiftL2 P))
  (hp : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a p))
  (hq : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a q))

/-- The actual path representing p·∇q, where the derivative is spatial and the angle is retained. -/
def advectionPath : C(K,LiftL2 P) :=
  ∑ i : Fin 3, scalarDerivativeProductPath P (component i) (component_norm i) p q hp hq i.succ

theorem advectionPath_orbit :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate P a (advectionPath P p q hp hq)) := by
  simp only [advectionPath, map_sum]
  exact ContDiff.sum (fun i _ =>
    scalarDerivativeProductPath_orbit P (component i) (component_norm i) p q hp hq i.succ)

theorem advectionPath_ae (t : K) :
    (advectionPath P p q hp hq t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => fieldFDeriv P (pointField P q hq t) x (pointField P p hp t x,0) := by
  let r := fun i : Fin 3 =>
    scalarDerivativeProductPath P (component i) (component_norm i) p q hp hq i.succ
  have ht (i : Fin 3) : (r i t : LiftDomain P → Space) =ᵐ[liftMeasure P]
      fun x => component i (pointField P p hp t x) •
        fieldFDeriv P (pointField P q hq t) x (standardDirection i.succ) := by
    filter_upwards [pointField_ae P (r i)
      (scalarDerivativeProductPath_orbit P (component i) (component_norm i) p q hp hq i.succ) t]
      with x hx
    exact hx.trans (pointField_scalarDerivativeProductPath P (component i) (component_norm i)
      p q hp hq i.succ t x)
  have hall := Filter.eventually_all.mpr ht
  have hs := Lp.coeFn_fun_finsetSum (univ : Finset (Fin 3)) (fun i => r i t)
  filter_upwards [hs,hall] with x hs hx
  change (∑ i : Fin 3, r i t) x = _
  rw [hs]
  exact (sum_congr rfl (fun i _ => hx i)).trans
    (spatial_advection_components _ (pointField P p hp t x))

theorem pointField_advectionPath (t : K) (x : LiftDomain P) :
    pointField P (advectionPath P p q hp hq) (advectionPath_orbit P p q hp hq) t x =
      fieldFDeriv P (pointField P q hq t) x (pointField P p hp t x,0) := by
  have hD := (pointField_fderiv_joint_continuous P q hq).comp
    ((continuous_const : Continuous (fun _ : LiftDomain P => t)).prodMk continuous_id)
  have he := Measure.eq_of_ae_eq
    ((pointField_ae P _ (advectionPath_orbit P p q hp hq) t).symm.trans
      (advectionPath_ae P p q hp hq t))
    (smoothField_continuous P _ (pointField_smooth P _ _ t))
    (hD.clm_apply ((smoothField_continuous P _ (pointField_smooth P p hp t)).prodMk continuous_const))
  exact congrFun he x

/-- Actual H6 word blocks for spatial advection consume just one derivative shift. -/
theorem advectionPath_majorant (R A C : ℝ) (hR : 0 ≤ R) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (d e : ℕ) (a : LiftTangent)
    (hb : ∀ n, block standardDirection 6 (fun b : LiftTangent => pathTranslate P b p) n a ≤
      A*majorant R d n)
    (hc : ∀ n, block standardDirection 6 (fun b : LiftTangent => pathTranslate P b q) n a ≤
      C*majorant R e n) (n : ℕ) :
    block standardDirection 6 (fun b : LiftTangent => pathTranslate P b (advectionPath P p q hp hq)) n a ≤
      (9*productBlockConstant P*A*C)*majorant R (d+e+1) n := by
  let f := fun i : Fin 3 => fun b : LiftTangent => pathTranslate P b
    (scalarDerivativeProductPath P (component i) (component_norm i) p q hp hq i.succ)
  have he : (fun b : LiftTangent => pathTranslate P b (advectionPath P p q hp hq)) =
      ∑ i : Fin 3, f i := by
    funext b
    simp only [advectionPath, map_sum, f, Finset.sum_apply]
  rw [he]
  have h := block_finset_sum_le standardDirection 6 univ f
    (fun i _ => scalarDerivativeProductPath_orbit P (component i) (component_norm i) p q hp hq i.succ) n a
  exact h.trans ((sum_le_sum (fun i _ => scalarDerivativeProductPath_majorant P
    (component i) (component_norm i) p q hp hq i.succ R A C hR hA hC d e a hb hc n)).trans_eq
      (by simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]; ring))

end EulerCylinderPathProduct
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Rectangular coefficient fields acting on actual spatial L²

Bounded continuous fields of operators E→F act on genuine Bochner L²
classes, with their literal pointwise representatives. The action restricts
to the closed supported spaces, where its norm needs a bound only on the
support region. This supplies the physical frame and projected forcing maps.
-/

noncomputable section

namespace EulerLpOperatorField

open Set MeasureTheory ContinuousLinearMap EulerLpSupportedSubspace
open scoped BoundedContinuousFunction

variable {α E F : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] (μ : Measure α)
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ (E →L[ℝ] F)) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ (E →L[ℝ] F)) := inferInstance
private local instance : NormedAddCommGroup (Lp E 2 μ) := inferInstance
private local instance : NormedSpace ℝ (Lp E 2 μ) := inferInstance
private local instance : NormedAddCommGroup (Lp F 2 μ) := inferInstance
private local instance : NormedSpace ℝ (Lp F 2 μ) := inferInstance
private local instance : NormedAddCommGroup (Lp E 2 μ →L[ℝ] Lp F 2 μ) := inferInstance
private local instance : NormedSpace ℝ (Lp E 2 μ →L[ℝ] Lp F 2 μ) := inferInstance

/-- Literal coefficient application is genuinely square integrable. -/
theorem apply_memLp (A : α →ᵇ (E →L[ℝ] F)) (u : Lp E 2 μ) :
    MemLp (fun x => A x (u x)) 2 μ := by
  apply (Lp.memLp u).of_le_mul (c := ‖A‖)
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      (A.continuous.aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))
  · exact Filter.Eventually.of_forall (fun x => ((A x).le_opNorm (u x)).trans
      (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _)))

/-- Actual application to a Bochner L² class. -/
def applyField (A : α →ᵇ (E →L[ℝ] F)) (u : Lp E 2 μ) : Lp F 2 μ :=
  (apply_memLp μ A u).toLp (fun x => A x (u x))

theorem applyField_ae (A : α →ᵇ (E →L[ℝ] F)) (u : Lp E 2 μ) :
    applyField μ A u =ᵐ[μ] fun x => A x (u x) := (apply_memLp μ A u).coeFn_toLp

def fullLinear (A : α →ᵇ (E →L[ℝ] F)) : Lp E 2 μ →ₗ[ℝ] Lp F 2 μ where
  toFun := applyField μ A
  map_add' u v := by
    apply Lp.ext
    filter_upwards [applyField_ae μ A (u+v), applyField_ae μ A u, applyField_ae μ A v,
      Lp.coeFn_add u v, Lp.coeFn_add (applyField μ A u) (applyField μ A v)] with x huv hu hv hsum hout
    simp only [Pi.add_apply] at hsum hout
    rw [huv,hout,hu,hv,hsum,map_add]
  map_smul' r u := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [applyField_ae μ A (r • u), applyField_ae μ A u,
      Lp.coeFn_smul r u, Lp.coeFn_smul r (applyField μ A u)] with x hru hu hin hout
    simp only [Pi.smul_apply] at hin hout
    rw [hru,hout,hu,hin,map_smul]

theorem applyField_norm (A : α →ᵇ (E →L[ℝ] F)) (u : Lp E 2 μ) :
    ‖applyField μ A u‖ ≤ ‖A‖*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [applyField_ae μ A u] with x hx
  rw [hx]
  exact ((A x).le_opNorm (u x)).trans
    (mul_le_mul_of_nonneg_right (A.norm_coe_le_norm x) (norm_nonneg _))

/-- The actual bounded rectangular multiplier on full spatial L². -/
def full (A : α →ᵇ (E →L[ℝ] F)) : Lp E 2 μ →L[ℝ] Lp F 2 μ :=
  (fullLinear μ A).mkContinuous ‖A‖ (applyField_norm μ A)

theorem full_ae (A : α →ᵇ (E →L[ℝ] F)) (u : Lp E 2 μ) :
    full μ A u =ᵐ[μ] fun x => A x (u x) := applyField_ae μ A u

theorem full_norm (A : α →ᵇ (E →L[ℝ] F)) : ‖full μ A‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg A) (applyField_norm μ A)

theorem full_add (A B : α →ᵇ (E →L[ℝ] F)) : full μ (A+B) = full μ A+full μ B := by
  apply ContinuousLinearMap.ext
  intro u
  change full μ (A+B) u = full μ A u+full μ B u
  apply Lp.ext
  filter_upwards [full_ae μ (A+B) u, full_ae μ A u, full_ae μ B u,
    Lp.coeFn_add (full μ A u) (full μ B u)] with x hab ha hb hout
  simp only [Pi.add_apply] at hout
  rw [hab,hout,ha,hb]
  rfl

theorem full_smul (r : ℝ) (A : α →ᵇ (E →L[ℝ] F)) : full μ (r • A) = r • full μ A := by
  apply ContinuousLinearMap.ext
  intro u
  change full μ (r • A) u = r • full μ A u
  apply Lp.ext
  filter_upwards [full_ae μ (r • A) u, full_ae μ A u, Lp.coeFn_smul r (full μ A u)] with x hr ha hout
  simp only [Pi.smul_apply] at hout
  rw [hr,hout,ha]
  rfl

/-- Rectangular multiplier formation is itself a linear contraction. -/
def fullMap : (α →ᵇ (E →L[ℝ] F)) →L[ℝ] (Lp E 2 μ →L[ℝ] Lp F 2 μ) where
  toLinearMap := { toFun := full μ, map_add' := full_add μ, map_smul' := full_smul μ }
  cont := AddMonoidHomClass.continuous_of_bound
    ({ toFun := full μ, map_add' := full_add μ, map_smul' := full_smul μ } :
      (α →ᵇ (E →L[ℝ] F)) →ₗ[ℝ] (Lp E 2 μ →L[ℝ] Lp F 2 μ)) 1
    (fun A => by
      change ‖full μ A‖ ≤ (1 : ℝ)*‖A‖
      simpa only [one_mul] using full_norm μ A)

theorem fullMap_norm : ‖fullMap (E := E) (F := F) μ‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  change ‖full μ A‖ ≤ (1 : ℝ)*‖A‖
  simpa only [one_mul] using full_norm μ A

end EulerLpOperatorField

namespace EulerLpOperatorField

open Set MeasureTheory ContinuousLinearMap EulerLpSupportedSubspace
open scoped BoundedContinuousFunction

variable {α E F : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] (μ : Measure α)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (S : Set α) (hS : MeasurableSet S)

theorem full_mem (A : α →ᵇ (E →L[ℝ] F)) (u : supportedSpace (V := E) μ S hS) :
    full μ A (u : Lp E 2 μ) ∈ supportedSpace μ S hS := by
  apply (mem_supportedSpace_ae μ S hS _).2
  filter_upwards [full_ae μ A (u : Lp E 2 μ),
    (mem_supportedSpace_ae μ S hS (u : Lp E 2 μ)).1 u.property] with x ha hu hx
  rw [ha,hu hx,map_zero]

/-- The genuine rectangular multiplier between the supported Hilbert spaces. -/
def supported (A : α →ᵇ (E →L[ℝ] F)) :
    supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS :=
  ((full μ A).comp (supportedSpace μ S hS).subtypeL).codRestrict
    (supportedSpace μ S hS) (full_mem μ S hS A)

theorem supported_ae (A : α →ᵇ (E →L[ℝ] F)) (u : supportedSpace (V := E) μ S hS) :
    ((supported μ S hS A u : supportedSpace (V := F) μ S hS) : Lp F 2 μ) =ᵐ[μ]
      fun x => A x ((u : Lp E 2 μ) x) := full_ae μ A u

/-- Only values on the supporting region enter the actual operator norm. -/
theorem supported_norm (A : α →ᵇ (E →L[ℝ] F)) (C : ℝ) (hC : 0 ≤ C)
    (hA : ∀ x ∈ S, ‖A x‖ ≤ C) : ‖supported μ S hS A‖ ≤ C := by
  apply opNorm_le_bound _ hC
  intro u
  change ‖full μ A (u : Lp E 2 μ)‖ ≤ C*‖(u : Lp E 2 μ)‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [full_ae μ A (u : Lp E 2 μ),
    (mem_supportedSpace_ae μ S hS (u : Lp E 2 μ)).1 u.property] with x ha hu
  rw [ha]
  by_cases hx : x ∈ S
  · exact ((A x).le_opNorm _).trans (mul_le_mul_of_nonneg_right (hA x hx) (norm_nonneg _))
  · simp only [hu hx,map_zero,norm_zero,mul_zero,le_refl]

/-- A pointwise lower frame bound becomes the actual spatial-L² lower frame bound. -/
theorem supported_norm_sq_lower (A : α →ᵇ (E →L[ℝ] F)) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ x ∈ S, ∀ v : E, c*‖v‖^2 ≤ ‖A x v‖^2)
    (u : supportedSpace (V := E) μ S hS) :
    c*‖u‖^2 ≤ ‖supported μ S hS A u‖^2 := by
  have hroot : (Real.sqrt c)^2 = c := Real.sq_sqrt hc
  have h : ‖Real.sqrt c • (u : Lp E 2 μ)‖ ≤ ‖full μ A (u : Lp E 2 μ)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [full_ae μ A (u : Lp E 2 μ), Lp.coeFn_smul (Real.sqrt c) (u : Lp E 2 μ),
      (mem_supportedSpace_ae μ S hS (u : Lp E 2 μ)).1 u.property] with x ha hs hu
    rw [ha,hs,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg c)]
    by_cases hx : x ∈ S
    · apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _)) (norm_nonneg _)).1
      rw [mul_pow,hroot]
      exact hA x hx _
    · simp only [hu hx,map_zero,norm_zero,mul_zero,le_refl]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg c)] at h
  have hs := (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg c) (norm_nonneg _)) (norm_nonneg _)).2 h
  change c*‖(u : Lp E 2 μ)‖^2 ≤ ‖full μ A (u : Lp E 2 μ)‖^2
  simpa only [mul_pow,hroot] using hs

end EulerLpOperatorField
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual time derivatives of uniformly continuous bounded fields

Pointwise derivatives identify a derivative in the bounded-field norm when
both the field and prescribed derivative are continuous in that norm. The
proof uses the Bochner fundamental theorem of calculus and bounded evaluation.
-/

noncomputable section

namespace EulerBoundedFieldTimeDerivative

open Set MeasureTheory ContinuousLinearMap EulerVolterraConvolution
open scoped BoundedContinuousFunction

variable {X W : Type*} [TopologicalSpace X] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [CompleteSpace W]
variable (T : ℝ) (hT : 0 ≤ T) (A A' : C(Icc (0 : ℝ) T,X →ᵇ W))

/-- Pointwise derivatives imply the exact integral identity in the bounded-field space. -/
theorem integral_eq_sub
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : X,
      HasDerivWithinAt (fun s => extendPath T hT A s x)
        (extendPath T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    (∫ s in (0 : ℝ)..t, extendPath T hT A' s) =
      extendPath T hT A t - extendPath T hT A 0 := by
  apply BoundedContinuousFunction.ext
  intro x
  let ev : (X →ᵇ W) →L[ℝ] W := BoundedContinuousFunction.evalCLM ℝ x
  have hcA := ev.continuous.comp (extendPath_continuous T hT A)
  have hcA' := ev.continuous.comp (extendPath_continuous T hT A')
  calc
    (∫ s in (0 : ℝ)..t, extendPath T hT A' s) x =
        ∫ s in (0 : ℝ)..t, extendPath T hT A' s x := by
      exact (ev.intervalIntegral_comp_comm ((extendPath_continuous T hT A').intervalIntegrable 0 t)).symm
    _ = extendPath T hT A t x - extendPath T hT A 0 x := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hcA.continuousOn
        ?_ (hcA'.intervalIntegrable 0 t)
      intro s hs
      have hsT : s < T := hs.2.trans_le ht.2
      exact (hpoint s ⟨hs.1.le, hsT.le⟩ x).hasDerivAt (Icc_mem_nhds hs.1 hsT)

/-- This is a genuine derivative in the uniform bounded-field norm. -/
theorem hasDerivWithinAt
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : X,
      HasDerivWithinAt (fun s => extendPath T hT A s x)
        (extendPath T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT A) (extendPath T hT A' t) (Icc (0 : ℝ) T) t := by
  have hc := extendPath_continuous T hT A'
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 t)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  apply (hd.const_add (extendPath T hT A 0)).hasDerivWithinAt.congr_of_mem ?_ ht
  intro s hs
  rw [integral_eq_sub T hT A A' hpoint s hs]
  abel

end EulerBoundedFieldTimeDerivative
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual rectangular L² frame paths and their time derivatives

The coefficient-to-operator map is a contraction on supported Hilbert spaces.
Continuous coefficient paths and their literal pointwise time derivatives
therefore give genuine operator paths and derivatives. Frame lower bounds,
quadratic upper bounds and pointwise composition identities pass to these
actual L² operators without a support-margin constant.
-/

noncomputable section

namespace EulerLpOperatorField

open Set MeasureTheory ContinuousLinearMap InnerProductSpace EulerLpSupportedSubspace
  EulerVolterraConvolution
open scoped BoundedContinuousFunction

variable {α E F : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]
  [SecondCountableTopology α] (μ : Measure α) (S : Set α) (hS : MeasurableSet S)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (supportedSpace (V := E) μ S hS) := inferInstance
private local instance : NormedSpace ℝ (supportedSpace (V := E) μ S hS) := inferInstance
private local instance : NormedAddCommGroup (supportedSpace (V := F) μ S hS) := inferInstance
private local instance : NormedSpace ℝ (supportedSpace (V := F) μ S hS) := inferInstance
private local instance : NormedAddCommGroup
    (supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) := inferInstance
private local instance : NormedSpace ℝ
    (supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) := inferInstance

/-- Linearity in the actual rectangular coefficient field. -/
theorem supported_add (A B : α →ᵇ E →L[ℝ] F) :
    supported μ S hS (A+B) = supported μ S hS A + supported μ S hS B := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change full μ (A+B) (u : Lp E 2 μ) = full μ A (u : Lp E 2 μ) + full μ B (u : Lp E 2 μ)
  rw [full_add]
  rfl

theorem supported_smul (r : ℝ) (A : α →ᵇ E →L[ℝ] F) :
    supported μ S hS (r • A) = r • supported μ S hS A := by
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  change full μ (r • A) (u : Lp E 2 μ) = r • full μ A (u : Lp E 2 μ)
  rw [full_smul]
  rfl

/-- The literal linear dependence of the supported multiplier on its coefficient. -/
def supportedLinear : (α →ᵇ E →L[ℝ] F) →ₗ[ℝ]
    (supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) where
  toFun := supported μ S hS
  map_add' := supported_add μ S hS
  map_smul' := supported_smul μ S hS

/-- The real coefficient-to-L²-operator map on the supported spaces. -/
def supportedMap : (α →ᵇ E →L[ℝ] F) →L[ℝ]
    (supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) where
  toLinearMap := supportedLinear μ S hS
  cont := AddMonoidHomClass.continuous_of_bound (supportedLinear μ S hS) 1 (fun A => by
    change ‖supported μ S hS A‖ ≤ 1*‖A‖
    simpa only [one_mul] using
      supported_norm μ S hS A ‖A‖ (norm_nonneg _) (fun x _ => A.norm_coe_le_norm x))

@[simp] theorem supportedMap_apply (A : α →ᵇ E →L[ℝ] F) : supportedMap μ S hS A = supported μ S hS A := rfl

theorem supportedMap_norm : ‖supportedMap (E := E) (F := F) μ S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  simpa only [one_mul,supportedMap_apply] using
    supported_norm μ S hS A ‖A‖ (norm_nonneg _) (fun x _ => A.norm_coe_le_norm x)

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

/-- The actual rectangular coefficient map uniformly along a compact time set. -/
def supportedPathMap : C(K,α →ᵇ E →L[ℝ] F) →L[ℝ]
    C(K,supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS) :=
  (supportedMap (E := E) (F := F) μ S hS).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem supportedPathMap_apply (A : C(K,α →ᵇ E →L[ℝ] F)) (t : K) :
    supportedPathMap μ S hS A t = supported μ S hS (A t) := rfl

theorem supportedPathMap_norm : ‖supportedPathMap (K := K) (E := E) (F := F) μ S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  exact (supported_norm μ S hS (A t) ‖A t‖ (norm_nonneg _) (fun x _ => (A t).norm_coe_le_norm x)).trans
    (A.norm_coe_le_norm t)

omit [CompactSpace K] in
/-- Every-time pointwise lower frame bounds hold on the real L² frame path. -/
theorem supportedPath_lower (A : C(K,α →ᵇ E →L[ℝ] F)) (c : ℝ) (hc : 0 ≤ c)
    (hA : ∀ t x, x ∈ S → ∀ v, c*‖v‖^2 ≤ ‖A t x v‖^2)
    (t : K) (u : supportedSpace (V := E) μ S hS) :
    c*‖u‖^2 ≤ ‖supportedPathMap μ S hS A t u‖^2 :=
  supported_norm_sq_lower μ S hS (A t) c hc (hA t) u

section Derivative

variable [CompleteSpace F]
  (T : ℝ) (hT : 0 ≤ T) (A A' : C(Icc (0 : ℝ) T,α →ᵇ E →L[ℝ] F))

/-- Literal pointwise coefficient time derivatives give the genuine within-time
operator derivative; no global time extension is assumed. -/
theorem supportedPath_hasDerivWithinAt
    (hpoint : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : α,
      HasDerivWithinAt (fun s => extendPath T hT A s x)
        (extendPath T hT A' t x) (Icc (0 : ℝ) T) t)
    (t : Icc (0 : ℝ) T) :
    HasDerivWithinAt (extendPath T hT (supportedPathMap μ S hS A))
      (supportedPathMap μ S hS A' t) (Icc (0 : ℝ) T) t := by
  have hfield := EulerBoundedFieldTimeDerivative.hasDerivWithinAt T hT A A' hpoint t t.property
  have hlinear : HasFDerivAt
      (fun B : α →ᵇ E →L[ℝ] F => supportedMap μ S hS B)
      (supportedMap μ S hS) (extendPath T hT A t) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := α →ᵇ E →L[ℝ] F)
      (F := supportedSpace (V := E) μ S hS →L[ℝ] supportedSpace (V := F) μ S hS)
      (supportedMap μ S hS)
  have hd := hlinear.comp_hasDerivWithinAt (t : ℝ) hfield
  change HasDerivWithinAt (fun s => supportedMap μ S hS (A (projIcc 0 T hT s)))
    (supportedMap μ S hS (A' t)) (Icc (0 : ℝ) T) t
  change HasDerivWithinAt (fun s => supportedMap μ S hS (A (projIcc 0 T hT s)))
    (supportedMap μ S hS (A' (projIcc 0 T hT t))) (Icc (0 : ℝ) T) t at hd
  rwa [projIcc_of_mem hT t.property] at hd

end Derivative

/-- A localized Hessian upper bound passes to its genuine supported L² operator. -/
theorem supported_quadratic_upper (A : α →ᵇ E →L[ℝ] E) (C : ℝ)
    (hA : ∀ x ∈ S, ∀ v, ⟪A x v,v⟫_ℝ ≤ C*‖v‖^2) (u : supportedSpace (V := E) μ S hS) :
    ⟪supported μ S hS A u,u⟫_ℝ ≤ C*‖u‖^2 := by
  change ⟪full μ A (u : Lp E 2 μ),(u : Lp E 2 μ)⟫_ℝ ≤ C*‖(u : Lp E 2 μ)‖^2
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,L2.inner_def,← integral_const_mul]
  apply integral_mono_ae (L2.integrable_inner (full μ A (u : Lp E 2 μ)) (u : Lp E 2 μ))
    ((L2.integrable_inner (u : Lp E 2 μ) (u : Lp E 2 μ)).const_mul C)
  filter_upwards [full_ae μ A (u : Lp E 2 μ),
    (mem_supportedSpace_ae μ S hS (u : Lp E 2 μ)).1 u.property] with x hx hu
  rw [hx,real_inner_self_eq_norm_sq]
  by_cases hs : x ∈ S
  · exact hA x hs _
  · simp only [hu hs,map_zero,inner_zero_left,norm_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,le_refl]

end EulerLpOperatorField
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Rectangular coefficient fields on the actual cylinder

Spatial fields of operators E→F act on R³×AddCircle L², and on its closed
spatial-support subspaces. All coefficient and continuous-path lifting maps
are contractions. The exact mixed-translation identity is proved on L²
classes, so projected forcing and physical-frame application can use the
same external-word calculus as the forward solution.
-/

noncomputable section

namespace EulerLpCylinderRectangular

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpSupportedSubspace EulerLpCylinderTranslation EulerLpCylinderPaths
  EulerMeanCoefficients
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {E F K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (LiftDomain period →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (LiftDomain period →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 period E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 period E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 period F) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 period F) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K,CylinderL2 period E) := inferInstance
private local instance : NormedSpace ℝ C(K,CylinderL2 period E) := inferInstance
private local instance : NormedAddCommGroup C(K,CylinderL2 period F) := inferInstance
private local instance : NormedSpace ℝ C(K,CylinderL2 period F) := inferInstance
private local instance : NormedAddCommGroup C(K,CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
private local instance : NormedSpace ℝ C(K,CylinderL2 period E →L[ℝ] CylinderL2 period F) := inferInstance
private local instance : NormedAddCommGroup (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) := inferInstance
private local instance : NormedSpace ℝ (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) := inferInstance

/-- Actual multiplication on cylinder L² by an angle-independent field. -/
def fullOperatorMap : (Space →ᵇ E →L[ℝ] F) →L[ℝ]
    (CylinderL2 period E →L[ℝ] CylinderL2 period F) :=
  (EulerLpOperatorField.fullMap (E := E) (F := F) (liftMeasure period)).comp (fieldLift period)

@[simp] theorem fullOperatorMap_apply (A : Space →ᵇ E →L[ℝ] F) :
    fullOperatorMap period A = EulerLpOperatorField.full (liftMeasure period) (fieldLift period A) := rfl

theorem fullOperatorMap_norm : ‖fullOperatorMap (E := E) (F := F) period‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul,fullOperatorMap_apply]
  exact (EulerLpOperatorField.full_norm (liftMeasure period) (fieldLift period A)).trans
    ((fieldLift period).le_opNorm A |>.trans (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (fieldLift_norm (W := E →L[ℝ] F) period) (norm_nonneg A)))

/-- The same contraction uniformly along a compact time set. -/
def fullPathMap : C(K,Space →ᵇ E →L[ℝ] F) →L[ℝ]
    C(K,CylinderL2 period E →L[ℝ] CylinderL2 period F) :=
  (fullOperatorMap (E := E) (F := F) period).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem fullPathMap_apply (A : C(K,Space →ᵇ E →L[ℝ] F)) (t : K) :
    fullPathMap period A t = fullOperatorMap period (A t) := rfl

theorem fullPathMap_norm : ‖fullPathMap (K := K) (E := E) (F := F) period‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  exact ((fullOperatorMap (E := E) (F := F) period).le_opNorm (A t)).trans
    ((mul_le_mul_of_nonneg_right (fullOperatorMap_norm (E := E) (F := F) period) (norm_nonneg (A t))).trans
      (by simpa only [one_mul] using A.norm_coe_le_norm t))

/-- The actual coefficient-to-multiplication map on continuous cylinder paths. -/
def fullMultiplierMap : C(K,Space →ᵇ E →L[ℝ] F) →L[ℝ]
    (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) :=
  (EulerContinuousPathCalculus.coefficientMap (K := K)
    (E := CylinderL2 period E) (F := CylinderL2 period F)).comp (fullPathMap period)

@[simp] theorem fullMultiplierMap_apply (A : C(K,Space →ᵇ E →L[ℝ] F))
    (u : C(K,CylinderL2 period E)) (t : K) :
    fullMultiplierMap period A u t = fullOperatorMap period (A t) (u t) := rfl

theorem fullMultiplierMap_norm : ‖fullMultiplierMap (K := K) (E := E) (F := F) period‖ ≤ 1 := by
  calc
    _ ≤ ‖EulerContinuousPathCalculus.coefficientMap (K := K)
        (E := CylinderL2 period E) (F := CylinderL2 period F)‖ *
        ‖fullPathMap (K := K) (E := E) (F := F) period‖ :=
      ContinuousLinearMap.opNorm_comp_le
        (EulerContinuousPathCalculus.coefficientMap (K := K)
          (E := CylinderL2 period E) (F := CylinderL2 period F))
        (fullPathMap (K := K) (E := E) (F := F) period)
    _ ≤ 1 * 1 := mul_le_mul
      (EulerContinuousPathCalculus.coefficientMap_norm (K := K)
        (E := CylinderL2 period E) (F := CylinderL2 period F))
      (fullPathMap_norm (K := K) (E := E) (F := F) period)
      (norm_nonneg (fullPathMap (K := K) (E := E) (F := F) period)) zero_le_one
    _ = 1 := one_mul 1

/-- Literal mixed translations intertwine the actual rectangular L² multipliers. -/
theorem fullOperator_translation (a : LiftTangent) (A : Space →ᵇ E →L[ℝ] F)
    (u : CylinderL2 period E) :
    fullOperatorMap period (translated A a.1) (translate period a u) =
      translate period a (fullOperatorMap period A u) := by
  apply Lp.ext
  filter_upwards [EulerLpOperatorField.full_ae (liftMeasure period) (fieldLift period (translated A a.1))
      (translate period a u),
    translate_ae period a u,
    translate_ae period a (fullOperatorMap period A u),
    (measurePreserving_translation period (coveringMap period a)).quasiMeasurePreserving.ae
      (EulerLpOperatorField.full_ae (liftMeasure period) (fieldLift period A) u)]
    with x hl hu hr hA
  change (EulerLpOperatorField.full (liftMeasure period) (fieldLift period (translated A a.1))
    (translate period a u)) x = (translate period a (fullOperatorMap period A u)) x
  rw [hl,hu,hr]
  exact hA.symm

/-- The exact mixed-translation identity holds in the uniform continuous-path space. -/
theorem fullMultiplier_translation (a : LiftTangent) (A : C(K,Space →ᵇ E →L[ℝ] F))
    (u : C(K,CylinderL2 period E)) :
    fullMultiplierMap period (translateCoefficientPath A a.1) (pathTranslate period a u) =
      pathTranslate period a (fullMultiplierMap period A u) := by
  apply ContinuousMap.ext
  intro t
  exact fullOperator_translation period a (A t) (u t)

variable (S : Set Space) (hS : MeasurableSet S)

private local instance : NormedAddCommGroup (Supported period E S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period E S hS) := inferInstance
private local instance : NormedAddCommGroup (Supported period F S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period F S hS) := inferInstance
private local instance : NormedAddCommGroup (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
private local instance : NormedSpace ℝ (Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
private local instance : NormedAddCommGroup C(K,Supported period E S hS) := inferInstance
private local instance : NormedSpace ℝ C(K,Supported period E S hS) := inferInstance
private local instance : NormedAddCommGroup C(K,Supported period F S hS) := inferInstance
private local instance : NormedSpace ℝ C(K,Supported period F S hS) := inferInstance
private local instance : NormedAddCommGroup C(K,Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
private local instance : NormedSpace ℝ C(K,Supported period E S hS →L[ℝ] Supported period F S hS) := inferInstance
private local instance : NormedAddCommGroup (C(K,Supported period E S hS) →L[ℝ] C(K,Supported period F S hS)) := inferInstance
private local instance : NormedSpace ℝ (C(K,Supported period E S hS) →L[ℝ] C(K,Supported period F S hS)) := inferInstance

/-- Restriction to the closed spatial-support subspaces. -/
def supportedOperatorMap : (Space →ᵇ E →L[ℝ] F) →L[ℝ]
    (Supported period E S hS →L[ℝ] Supported period F S hS) :=
  (EulerLpOperatorField.supportedMap (E := E) (F := F)
    (liftMeasure period) (spatialSet period S) (spatialSet_measurable period S hS)).comp (fieldLift period)

@[simp] theorem supportedOperatorMap_coe (A : Space →ᵇ E →L[ℝ] F) (u : Supported period E S hS) :
    (supportedOperatorMap period S hS A u : CylinderL2 period F) =
      fullOperatorMap period A (u : CylinderL2 period E) := rfl

theorem supportedOperatorMap_norm : ‖supportedOperatorMap (E := E) (F := F) period S hS‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  exact (EulerLpOperatorField.supported_norm (liftMeasure period) (spatialSet period S)
    (spatialSet_measurable period S hS) (fieldLift period A) ‖A‖ (norm_nonneg A)
    (fun x _ => A.norm_coe_le_norm x.1))

def supportedPathMap : C(K,Space →ᵇ E →L[ℝ] F) →L[ℝ]
    C(K,Supported period E S hS →L[ℝ] Supported period F S hS) :=
  (supportedOperatorMap (E := E) (F := F) period S hS).compLeftContinuous ℝ K

def supportedMultiplierMap : C(K,Space →ᵇ E →L[ℝ] F) →L[ℝ]
    (C(K,Supported period E S hS) →L[ℝ] C(K,Supported period F S hS)) :=
  (EulerContinuousPathCalculus.coefficientMap (K := K)
    (E := Supported period E S hS) (F := Supported period F S hS)).comp (supportedPathMap period S hS)

@[simp] theorem supportedMultiplierMap_apply (A : C(K,Space →ᵇ E →L[ℝ] F))
    (u : C(K,Supported period E S hS)) (t : K) :
    supportedMultiplierMap period S hS A u t = supportedOperatorMap period S hS (A t) (u t) := rfl

/-- Inclusion identifies the supported product with the actual full-cylinder product. -/
theorem include_supportedMultiplier (A : C(K,Space →ᵇ E →L[ℝ] F))
    (u : C(K,Supported period E S hS)) :
    includePath period S hS (supportedMultiplierMap period S hS A u) =
      fullMultiplierMap period A (includePath period S hS u) := rfl

end EulerLpCylinderRectangular
end
end EulerChunkUnit

section EulerChunkUnit

/-! The same-radius fixed-Sobolev product estimate needs bounds only at the base parameter. -/

noncomputable section

namespace EulerParameterWordGevrey

open ContinuousLinearMap EulerGevrey EulerOperatorGevreyCalculus
open scoped ContDiff

variable {P E F ι : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

/-- A frozen-parameter product estimate. The field radius is unchanged. -/
theorem block_clm_apply_gevrey_at (directions : ι → P) (q : ℕ)
    (A : P → E →L[ℝ] F) (f : P → E)
    (hA : ContDiff ℝ ∞ A) (hf : ContDiff ℝ ∞ f) (x : P)
    (Rc R C D : ℝ) (hRc : 0 ≤ Rc) (hRcR : Rc ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hcoeff : ∀ n, coefficientBlock directions q A n x ≤ C*majorant Rc 0 n)
    (d : ℕ) (hfield : ∀ n, block directions q f n x ≤ D*majorant R d n)
    (n : ℕ) :
    block directions q (fun y => A y (f y)) n x ≤ (3*C*D)*majorant R d n := by
  have hR : 0 ≤ R := hRc.trans hRcR
  have hc (k : ℕ) : |coefficientBlock directions q A k x| ≤ C*majorant R 0 k := by
    rw [abs_of_nonneg (coefficientBlock_nonneg directions q A k x)]
    exact (hcoeff k).trans (mul_le_mul_of_nonneg_left
      (majorant_radius_mono Rc R hRc hRcR 0 k) hC)
  have hf' (k : ℕ) : |block directions q f k x| ≤ D*majorant R d k := by
    rw [abs_of_nonneg (block_nonneg directions q f k x)]
    exact hfield k
  have hp := sequence_product_majorant R C D hR hC hD 0 d
    (fun k => coefficientBlock directions q A k x)
    (fun k => block directions q f k x) hc hf' n
  exact (block_clm_apply_le directions q A f hA hf n x).trans
    ((le_abs_self _).trans (by simpa only [Nat.zero_add, EulerJetProductBounds.leibnizConvolution] using hp))

end EulerParameterWordGevrey
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Same-radius mixed cylinder bounds for the physical frame and forcing

The translated coefficient is lifted through actual norm-one maps. Only
its coefficient radius pays the finite alphabet and fixed Sobolev order.
The input field's external-word radius is preserved by the true product
estimate, using bounds only at the base translation.
-/

noncomputable section

namespace EulerLpCylinderRectangular

open Set ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerLpCylinderTranslation EulerLpCylinderPaths EulerMeanCoefficients
  EulerGevrey EulerParameterWordGevrey
open scoped BoundedContinuousFunction ContDiff

variable (period : ℝ) [Fact (0 < period)]
  {E F K ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [TopologicalSpace K] [CompactSpace K] [Fintype ι]

private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup C(K,Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ C(K,Space →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 period E) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 period E) := inferInstance
private local instance : NormedAddCommGroup (CylinderL2 period F) := inferInstance
private local instance : NormedSpace ℝ (CylinderL2 period F) := inferInstance
private local instance : NormedAddCommGroup C(K,CylinderL2 period E) := inferInstance
private local instance : NormedSpace ℝ C(K,CylinderL2 period E) := inferInstance
private local instance : NormedAddCommGroup C(K,CylinderL2 period F) := inferInstance
private local instance : NormedSpace ℝ C(K,CylinderL2 period F) := inferInstance
private local instance : NormedAddCommGroup (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) := inferInstance
private local instance : NormedSpace ℝ (C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F)) := inferInstance

variable (A : C(K,Space →ᵇ E →L[ℝ] F)) (hA : ContDiff ℝ ∞ (translateCoefficientPath A))

/-- The actual rectangular multiplier family under all four covering translations. -/
def mixedMultiplier (a : LiftTangent) : C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F) :=
  fullMultiplierMap period (translateCoefficientPath A a.1)

include hA in
theorem mixedMultiplier_contDiff : ContDiff ℝ ∞ (mixedMultiplier period A) :=
  (ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞)
    (E := C(K,Space →ᵇ E →L[ℝ] F))
    (F := C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F))
    (fullMultiplierMap period)).comp (hA.comp (ContinuousLinearMap.fst ℝ Space ℝ).contDiff)

include hA in
/-- The genuine mixed multiplier jets have exactly the bounded-field coefficient bound. -/
theorem mixedMultiplier_bound (n : ℕ) (C : ℝ)
    (hb : ∀ a, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) a‖ ≤ C) (a : LiftTangent) :
    ‖iteratedFDeriv ℝ n (mixedMultiplier period A) a‖ ≤ C := by
  let f := translateCoefficientPath A
  have hright : ‖iteratedFDeriv ℝ n (f ∘ ContinuousLinearMap.fst ℝ Space ℝ) a‖ ≤ C := by
    rw [(ContinuousLinearMap.fst ℝ Space ℝ).iteratedFDeriv_comp_right hA a ENat.LEInfty.out]
    apply (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    calc
      _ ≤ ‖iteratedFDeriv ℝ n f a.1‖ * ∏ _i : Fin n, (1 : ℝ) := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        exact Finset.prod_le_prod (fun _ _ => norm_nonneg _)
          (fun _ _ => ContinuousLinearMap.norm_fst_le ℝ Space ℝ)
      _ ≤ C := by simpa only [Finset.prod_const_one,mul_one] using hb a.1
  have hleft := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (𝕜 := ℝ) (E := LiftTangent)
    (F := C(K,Space →ᵇ E →L[ℝ] F))
    (G := C(K,CylinderL2 period E) →L[ℝ] C(K,CylinderL2 period F))
    (fullMultiplierMap period)
    ((hA.comp (ContinuousLinearMap.fst ℝ Space ℝ).contDiff).contDiffAt (x := a)) (n := n) ENat.LEInfty.out
  exact hleft.trans ((mul_le_mul_of_nonneg_right (fullMultiplierMap_norm period)
    (norm_nonneg _)).trans (by simpa only [one_mul] using hright))

include hA in
/-- Applying the physical frame or projected-forcing coefficient preserves actual mixed smoothness. -/
theorem product_orbit_contDiff (u : C(K,CylinderL2 period E))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a u)) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (fullMultiplierMap period A u)) := by
  have he : (fun a : LiftTangent => pathTranslate period a (fullMultiplierMap period A u)) =
      (fun a => mixedMultiplier period A a (pathTranslate period a u)) :=
    funext (fun a => (fullMultiplier_translation period a A u).symm)
  rw [he]
  exact (mixedMultiplier_contDiff period A hA).clm_apply hu

include hA in
/-- True fixed-Hq mixed word bounds for actual coefficient application. The
field radius R is identical on both sides. -/
theorem product_orbit_block_bound (directions : ι → LiftTangent) (hd : ∀ i, ‖directions i‖ ≤ 1) (q : ℕ)
    (u : C(K,CylinderL2 period E))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a u))
    (Rc C R D : ℝ) (hRc : 0 ≤ Rc) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (hR : sobolevCoefficientRadius ι Rc ≤ R)
    (hbA : ∀ n a, ‖iteratedFDeriv ℝ n (translateCoefficientPath A) a‖ ≤ C*majorant Rc 0 n)
    (d : ℕ) (hbu : ∀ n, block directions q (fun a : LiftTangent => pathTranslate period a u) n 0 ≤
      D*majorant R d n) (n : ℕ) :
    block directions q (fun a : LiftTangent => pathTranslate period a (fullMultiplierMap period A u)) n 0 ≤
      (3*sobolevCoefficientAmplitude ι q Rc C*D)*majorant R d n := by
  have he : (fun a : LiftTangent => pathTranslate period a (fullMultiplierMap period A u)) =
      (fun a => mixedMultiplier period A a (pathTranslate period a u)) :=
    funext (fun a => (fullMultiplier_translation period a A u).symm)
  rw [he]
  exact block_clm_apply_gevrey_at directions q (mixedMultiplier period A)
    (fun a : LiftTangent => pathTranslate period a u) (mixedMultiplier_contDiff period A hA) hu 0
    (sobolevCoefficientRadius ι Rc) R (sobolevCoefficientAmplitude ι q Rc C) D
    (sobolevCoefficientRadius_nonneg Rc hRc) hR (sobolevCoefficientAmplitude_nonneg q Rc C hRc hC) hD
    (fun j => coefficientBlock_of_tensor_bound directions hd q (mixedMultiplier period A)
      (mixedMultiplier_contDiff period A hA) Rc C hRc hC
      (fun k a => mixedMultiplier_bound period A hA k (C*majorant Rc 0 k) (hbA k) a) j 0)
    d hbu n

include hA in
theorem supported_product_orbit_contDiff (S : Set Space) (hS : MeasurableSet S)
    (u : C(K,Supported period E S hS))
    (hu : ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period S hS u))) :
    ContDiff ℝ ∞ (fun a : LiftTangent => pathTranslate period a (includePath period S hS
      (supportedMultiplierMap period S hS A u))) := by
  rw [include_supportedMultiplier]
  exact product_orbit_contDiff period A hA (includePath period S hS u) hu

end EulerLpCylinderRectangular
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual nonlinear and coefficient operations on raw cylinder-path witnesses. -/

noncomputable section

namespace EulerPacketCylinderField.Field

open Set MeasureTheory ContinuousLinearMap EulerSmoothLimit EulerLiftedGradientSpace
  EulerCylinderSmoothOrbit EulerLpCylinderTranslation EulerCylinderPathProduct
  EulerCylinderConstantMap EulerLpCylinderRectangular EulerMeanCoefficients EulerMetricTransport
  EulerLiftedWeakDerivative EulerCylinderSobolev EulerPacketProfileRecursion
open scoped ContDiff BoundedContinuousFunction

variable {P T : ℝ} [Fact (0 < P)] {raw raw' : VectorField}

def map (G : Field P T raw) (L : Space →L[ℝ] Space) :
    Field P T (fun z => L (raw z)) :=
  ofLifted (pathMap P L G.path) (pathMap_orbit_contDiff P L G.path G.orbit)
    (fun t x => L (pointField P G.path G.orbit t x))
    (fun t => L.continuous.comp (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)))
    (fun t => by
      filter_upwards [map_ae P L (G.path t),pointField_ae P G.path G.orbit t] with x hL hG
      exact hL.trans (congrArg L hG))
    (fun t x θ => congrArg L (G.raw_eq t x θ))

/-- The literal mixed derivative is represented by the actual derivative path. -/
def derivative (G : Field P T raw) (i : Fin 4) :
    Field P T (fun z => fderiv ℝ (fun y => raw (z.1,y)) z.2 (standardDirection i)) where
  path := derivativePath P G.path i
  orbit := derivativePath_orbit P G.path G.orbit i
  raw_eq t x θ := by
    rw [G.raw_fderiv]
    exact (pointField_derivativePath P G.path G.orbit i t (x,(θ : AddCircle P))).symm

def scalarProduct (G : Field P T raw) (H : Field P T raw')
    (L : Space →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) : Field P T (fun z => L (raw z) • raw' z) where
  path := scalarProductPath P L hL G.path H.path G.orbit H.orbit
  orbit := scalarProductPath_orbit P L hL G.path H.path G.orbit H.orbit
  raw_eq t x θ := by
    rw [G.raw_eq,H.raw_eq]
    exact (pointField_scalarProductPath P L hL G.path H.path G.orbit H.orbit t (x,(θ : AddCircle P))).symm

def bilinear (G : Field P T raw) (H : Field P T raw')
    (B : Space →L[ℝ] Space →L[ℝ] Space) : Field P T (fun z => B (raw z) (raw' z)) where
  path := bilinearProductPath P B G.path H.path G.orbit H.orbit
  orbit := bilinearProductPath_orbit P B G.path H.path G.orbit H.orbit
  raw_eq t x θ := by
    rw [G.raw_eq,H.raw_eq]
    exact (pointField_bilinearProductPath P B G.path H.path G.orbit H.orbit t (x,(θ : AddCircle P))).symm

/-- Spatial advection is the literal ordinary derivative of the second raw field. -/
def advection (G : Field P T raw) (H : Field P T raw') :
    Field P T (fun z => fderiv ℝ (fun y : Space => raw' (z.1,(y,z.2.2))) z.2.1 (raw z)) where
  path := advectionPath P G.path H.path G.orbit H.orbit
  orbit := advectionPath_orbit P G.path H.path G.orbit H.orbit
  raw_eq t x θ := by
    have he : (fun y : Space => raw' (t,(y,θ))) =
        fun y : Space => pointField P H.path H.orbit t (y,(θ : AddCircle P)) :=
      funext (fun y => H.raw_eq t y θ)
    rw [he,coverField_spatial_fderiv P _ (pointField_smooth P H.path H.orbit t),
      G.raw_eq,comp_apply,inl_apply]
    exact (pointField_advectionPath P G.path H.path G.orbit H.orbit t (x,(θ : AddCircle P))).symm

private local instance : NormedAddCommGroup (Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →L[ℝ] Space) := inferInstance
private local instance : NormedAddCommGroup (Space →ᵇ Space →L[ℝ] Space) := inferInstance
private local instance : NormedSpace ℝ (Space →ᵇ Space →L[ℝ] Space) := inferInstance

/-- A genuine smooth coefficient path multiplies a raw field without a new regularity premise. -/
def multiply (G : Field P T raw) (A : C(Icc (0 : ℝ) T,Space →ᵇ Space →L[ℝ] Space))
    (hA : ContDiff ℝ ∞ (translateCoefficientPath A))
    (coef : EulerPacketPointJets.Domain → Space →L[ℝ] Space)
    (hcoef : ∀ (t : Icc (0 : ℝ) T) x θ, coef (t,(x,θ)) = A t x) :
    Field P T (fun z => coef z (raw z)) :=
  ofLifted (fullMultiplierMap P A G.path) (product_orbit_contDiff P A hA G.path G.orbit)
    (fun t x => A t x.1 (pointField P G.path G.orbit t x))
    (fun t => ((A t).continuous.comp continuous_fst).clm_apply
      (smoothField_continuous P _ (pointField_smooth P G.path G.orbit t)))
    (fun t => by
      filter_upwards [EulerLpOperatorField.full_ae (liftMeasure P) (fieldLift P (A t)) (G.path t),
        pointField_ae P G.path G.orbit t] with x hM hG
      exact hM.trans (congrArg (A t x.1) hG))
    (fun t x θ => by rw [hcoef,G.raw_eq])

end EulerPacketCylinderField.Field
end
end EulerChunkUnit

section EulerChunkUnit

/-!
# Actual bounded-field bilinear and adjoint calculus

Pointwise application/composition are bounded bilinear maps in the genuine
uniform field norm, including on a noncompact spatial domain. Lifting these
maps to compact time paths preserves their norm bounds. These are the
coefficient maps used to construct the actual source forward generator.
-/

noncomputable section

namespace EulerBoundedFieldCalculus

open ContinuousLinearMap EulerTransverseGramInverse EulerOperatorGevreyCalculus EulerGevrey
open scoped BoundedContinuousFunction ContDiff

variable {α : Type*} [TopologicalSpace α]

section Bilinear

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private local instance : NormedAddCommGroup (F →L[ℝ] G) := inferInstance
private local instance : NormedSpace ℝ (F →L[ℝ] G) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] F →L[ℝ] G) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F →L[ℝ] G) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ F) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ F) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ G) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ G) := inferInstance

/-- The literal pointwise bounded bilinear field. -/
def bilinearValue (B : E →L[ℝ] F →L[ℝ] G) (f : α →ᵇ E) (g : α →ᵇ F) : α →ᵇ G :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => B (f x) (g x))
    ((B.continuous.comp f.continuous).clm_apply g.continuous) (‖B‖*‖f‖*‖g‖)
    (fun x => (B.le_opNorm₂ (f x) (g x)).trans
      (mul_le_mul (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg B))
        (g.norm_coe_le_norm x) (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg f))))

@[simp] theorem bilinearValue_apply (B : E →L[ℝ] F →L[ℝ] G) (f : α →ᵇ E) (g : α →ᵇ F) (x : α) :
    bilinearValue B f g x = B (f x) (g x) := rfl

theorem bilinearValue_norm (B : E →L[ℝ] F →L[ℝ] G) (f : α →ᵇ E) (g : α →ᵇ F) :
    ‖bilinearValue B f g‖ ≤ ‖B‖*‖f‖*‖g‖ :=
  BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) _

/-- Bilinearity is proved on the actual coefficient functions. -/
def bilinearLinear (B : E →L[ℝ] F →L[ℝ] G) : (α →ᵇ E) →ₗ[ℝ] (α →ᵇ F) →ₗ[ℝ] (α →ᵇ G) where
  toFun f :=
    { toFun := bilinearValue B f
      map_add' g h := by
        apply BoundedContinuousFunction.ext
        intro x
        exact map_add (B (f x)) (g x) (h x)
      map_smul' r g := by
        apply BoundedContinuousFunction.ext
        intro x
        exact map_smul (B (f x)) r (g x) }
  map_add' f g := by
    apply LinearMap.ext
    intro h
    apply BoundedContinuousFunction.ext
    intro x
    exact congrArg (fun L : F →L[ℝ] G => L (h x)) (map_add B (f x) (g x))
  map_smul' r f := by
    apply LinearMap.ext
    intro h
    apply BoundedContinuousFunction.ext
    intro x
    exact congrArg (fun L : F →L[ℝ] G => L (h x)) (map_smul B r (f x))

/-- The actual bilinear map on bounded continuous fields. -/
def bilinearMap (B : E →L[ℝ] F →L[ℝ] G) : (α →ᵇ E) →L[ℝ] (α →ᵇ F) →L[ℝ] (α →ᵇ G) :=
  (bilinearLinear B).mkContinuous₂ ‖B‖ (bilinearValue_norm B)

@[simp] theorem bilinearMap_apply (B : E →L[ℝ] F →L[ℝ] G) (f : α →ᵇ E) (g : α →ᵇ F) (x : α) :
    bilinearMap B f g x = B (f x) (g x) := rfl

theorem bilinearMap_norm (B : E →L[ℝ] F →L[ℝ] G) : ‖bilinearMap (α := α) B‖ ≤ ‖B‖ :=
  (bilinearLinear B).mkContinuous₂_norm_le (norm_nonneg B) (bilinearValue_norm B)

/-- Pointwise postcomposition preserves the coefficient map's norm bound. -/
theorem postcomposition_norm (L : E →L[ℝ] F) : ‖L.compLeftContinuousBounded α‖ ≤ ‖L‖ := by
  apply opNorm_le_bound _ (norm_nonneg L)
  intro f
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg L) (norm_nonneg f))).2
  intro x
  exact (L.le_opNorm (f x)).trans (mul_le_mul_of_nonneg_left (f.norm_coe_le_norm x) (norm_nonneg L))

end Bilinear

section Composition

variable {U E F : Type*}
  [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] F) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] F) := inferInstance
private local instance : NormedAddCommGroup ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F)) := inferInstance
private local instance : NormedSpace ℝ ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F)) := inferInstance

/-- The literal composition of two bounded operator fields. -/
def compositionMap : (α →ᵇ E →L[ℝ] F) →L[ℝ] (α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F) :=
  bilinearMap (compL ℝ U E F)

theorem compositionMap_norm : ‖compositionMap (α := α) (U := U) (E := E) (F := F)‖ ≤ 1 :=
  (bilinearMap_norm (compL ℝ U E F)).trans (norm_compL_le ℝ U E F)

@[simp] theorem compositionMap_apply (A : α →ᵇ E →L[ℝ] F) (B : α →ᵇ U →L[ℝ] E) (x : α) :
    compositionMap A B x = (A x).comp (B x) := rfl

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ E →L[ℝ] F)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ E →L[ℝ] F)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] F)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] F)) := inferInstance
private local instance : NormedAddCommGroup (C(K,(α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F))) := inferInstance
private local instance : NormedSpace ℝ (C(K,(α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ U →L[ℝ] F))) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] E) →L[ℝ] C(K,α →ᵇ U →L[ℝ] F)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] E) →L[ℝ] C(K,α →ᵇ U →L[ℝ] F)) := inferInstance

/-- Pointwise spatial composition, uniformly along a compact time path. -/
def pathCompositionMap : C(K,α →ᵇ E →L[ℝ] F) →L[ℝ]
    C(K,α →ᵇ U →L[ℝ] E) →L[ℝ] C(K,α →ᵇ U →L[ℝ] F) :=
  (EulerContinuousPathCalculus.coefficientMap (K := K)
    (E := α →ᵇ U →L[ℝ] E) (F := α →ᵇ U →L[ℝ] F)).comp
    ((compositionMap (α := α) (U := U) (E := E) (F := F)).compLeftContinuous ℝ K)

@[simp] theorem pathCompositionMap_apply (A : C(K,α →ᵇ E →L[ℝ] F))
    (B : C(K,α →ᵇ U →L[ℝ] E)) (t : K) (x : α) :
    pathCompositionMap A B t x = (A t x).comp (B t x) := rfl

theorem pathCompositionMap_norm : ‖pathCompositionMap (α := α) (K := K) (U := U) (E := E) (F := F)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply opNorm_le_bound _ (norm_nonneg A)
  intro B
  apply (ContinuousMap.norm_le _ (mul_nonneg (norm_nonneg A) (norm_nonneg B))).2
  intro t
  apply (BoundedContinuousFunction.norm_le (mul_nonneg (norm_nonneg A) (norm_nonneg B))).2
  intro x
  exact (opNorm_comp_le (A t x) (B t x)).trans
    (mul_le_mul (((A t).norm_coe_le_norm x).trans (A.norm_coe_le_norm t))
      (((B t).norm_coe_le_norm x).trans (B.norm_coe_le_norm t)) (norm_nonneg _) (norm_nonneg A))

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Genuine smoothness of pointwise field composition in the uniform time-space norm. -/
theorem pathComposition_contDiff (A : P → C(K,α →ᵇ E →L[ℝ] F))
    (B : P → C(K,α →ᵇ U →L[ℝ] E)) {n : ℕ∞ω} (hA : ContDiff ℝ n A) (hB : ContDiff ℝ n B) :
    ContDiff ℝ n (fun y => pathCompositionMap (A y) (B y)) :=
  ((ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := n)
    (E := C(K,α →ᵇ E →L[ℝ] F))
    (F := C(K,α →ᵇ U →L[ℝ] E) →L[ℝ] C(K,α →ᵇ U →L[ℝ] F))
    (pathCompositionMap (α := α) (K := K) (U := U) (E := E) (F := F))).comp hA).clm_apply hB

/-- The actual field product has the same factorial convolution bound. -/
theorem pathComposition_bound (A : P → C(K,α →ᵇ E →L[ℝ] F))
    (B : P → C(K,α →ᵇ U →L[ℝ] E)) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (R C D : ℝ) (hR : 0 ≤ R) (hC : 0 ≤ C) (hD : 0 ≤ D) (c d : ℕ)
    (hbA : ∀ n x, ‖iteratedFDeriv ℝ n A x‖ ≤ C*majorant R c n)
    (hbB : ∀ n x, ‖iteratedFDeriv ℝ n B x‖ ≤ D*majorant R d n) (n : ℕ) (x : P) :
    ‖iteratedFDeriv ℝ n (fun y => pathCompositionMap (A y) (B y)) x‖ ≤ (3*C*D)*majorant R (c+d) n :=
  bilinear_bound (pathCompositionMap (α := α) (K := K) (U := U) (E := E) (F := F))
    (pathCompositionMap_norm (α := α) (K := K) (U := U) (E := E) (F := F))
    A B hA hB R C D hR hC hD c d hbA hbB n x

end Composition

section Adjoint

variable {U E : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private local instance : NormedAddCommGroup (U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ U →L[ℝ] E) := inferInstance
private local instance : NormedAddCommGroup (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedSpace ℝ (α →ᵇ E →L[ℝ] U) := inferInstance
private local instance : NormedAddCommGroup ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ ((α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ E →L[ℝ] U)) := inferInstance

/-- The actual adjoint of every bounded coefficient operator. -/
def adjointMap : (α →ᵇ U →L[ℝ] E) →L[ℝ] (α →ᵇ E →L[ℝ] U) :=
  (realAdjoint (U := U) (E := E)).compLeftContinuousBounded α

@[simp] theorem adjointMap_apply (A : α →ᵇ U →L[ℝ] E) (x : α) : adjointMap A x = (A x).adjoint := rfl

theorem adjointMap_norm : ‖adjointMap (α := α) (U := U) (E := E)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).2
  intro x
  change ‖(A x).adjoint‖ ≤ ‖A‖
  rw [LinearIsometryEquiv.norm_map]
  exact A.norm_coe_le_norm x

variable {K : Type*} [TopologicalSpace K] [CompactSpace K]

private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] E)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedAddCommGroup (C(K,α →ᵇ U →L[ℝ] E) →L[ℝ] C(K,α →ᵇ E →L[ℝ] U)) := inferInstance
private local instance : NormedSpace ℝ (C(K,α →ᵇ U →L[ℝ] E) →L[ℝ] C(K,α →ᵇ E →L[ℝ] U)) := inferInstance

/-- The bounded adjoint map on entire coefficient paths. -/
def pathAdjointMap : C(K,α →ᵇ U →L[ℝ] E) →L[ℝ] C(K,α →ᵇ E →L[ℝ] U) :=
  (adjointMap (α := α) (U := U) (E := E)).compLeftContinuous ℝ K

omit [CompactSpace K] in
@[simp] theorem pathAdjointMap_apply (A : C(K,α →ᵇ U →L[ℝ] E)) (t : K) (x : α) :
    pathAdjointMap A t x = (A t x).adjoint := rfl

theorem pathAdjointMap_norm : ‖pathAdjointMap (α := α) (K := K) (U := U) (E := E)‖ ≤ 1 := by
  apply opNorm_le_bound _ zero_le_one
  intro A
  rw [one_mul]
  apply (ContinuousMap.norm_le _ (norm_nonneg A)).2
  intro t
  apply (BoundedContinuousFunction.norm_le (norm_nonneg A)).2
  intro x
  change ‖(A t x).adjoint‖ ≤ ‖A‖
  rw [LinearIsometryEquiv.norm_map]
  exact ((A t).norm_coe_le_norm x).trans (A.norm_coe_le_norm t)

end Adjoint

end EulerBoundedFieldCalculus
end
end EulerChunkUnit


