-- Prove2me | Definitions.hex_23.hex_26.Def_EulerChunk3641_005
-- name    : EulerChunk3641_005
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T03:15:58.618974+00:00
-- url     : https://prove2.me/theorems/23267ed2-1dbe-5739-9907-cb4ca8ef616b
-- title:
--   Euler blowup chunk 5 (#3641)
-- statement:
--   Chunk 5 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_4e.hex_05.Def_EulerChunk3641_004
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

section EulerChunkUnit

/-! The genuine external transport commutator as a bounded bilinear Sobolev operator. -/

noncomputable section

namespace EulerSobolevTransportCommutator

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMetricTransport EulerSobolevWordBlocks EulerH6Pressure EulerStrongSmoothJet
  EulerSobolevGevreyOperators EulerSobolevWordLevel EulerSobolevTransport EulerSobolevL2Product
  EulerFunctionalVelocity EulerH6Nonlinear EulerVectorCylinder EulerExternalTransportCommutator EulerTransportDerivatives
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

local instance commutatorGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance commutatorSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance
local instance commutatorBilinearGroup (q r : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period q →L[ℝ] SobolevSpace period q →L[ℝ] SobolevSpace period r) := inferInstance

/-- The actual difference D^w(z·D e)−z·D(D^w e), with all operands on their genuine Sobolev domains. -/
def externalCommutator {s : ℕ} (hs : 6 ≤ s) (n : ℕ) (w : Fin n → Fin 4) (hn : n+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    SobolevSpace period (s+1) →L[ℝ] SobolevSpace period (s+1) →L[ℝ] SobolevSpace period 6 :=
  ((ContinuousLinearMap.compL ℝ (SobolevSpace period (s+1)) (SobolevSpace period s) (SobolevSpace period 6)
    (wordAtLevel period 6 n w hn)).comp (transportBilinear period hs L hL)) -
  (transportBilinear period (by norm_num : 6 ≤ 6) L hL).bilinearComp
    (restrictOperator period (by omega : 7 ≤ s+1)) (wordAtLevel period 7 n w (by omega : n+7 ≤ s+1))

/-- Explicit actual Sobolev operands of the transport commutator. -/
theorem externalCommutator_apply {s : ℕ} (hs : 6 ≤ s) (n : ℕ) (w : Fin n → Fin 4) (hn : n+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    externalCommutator period hs n w hn L hL u v =
      wordAtLevel period 6 n w hn (transportBilinear period hs L hL u v) -
      transportBilinear period (by norm_num : 6 ≤ 6) L hL
        (restrictOperator period (by omega : 7 ≤ s+1) u)
        (wordAtLevel period 7 n w (by omega : n+7 ≤ s+1) v) := rfl

omit [Fact (0 < period)] in
/-- Classical transport of smooth cylinder fields is smooth. -/
theorem transportField_smooth (b : LiftDomain period → EulerSobolev.Domain 4) (g : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (transportField period 3 b g) x) := by
  apply smooth_sum period Finset.univ
  intro i _ x
  exact (postcomp_smooth period (coordinate 4 i) b hb x).smul (fieldDerivative_smooth period _ g hg x)

/-- The actual Sobolev transport is the classical transport by its assembled four-dimensional velocity. -/
theorem transport_ae_velocityMap {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (value period (transportBilinear period hs L hL u v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      transportField period 3 (velocityMap L ∘ f) g := by
  have heq : (fun x => ∑ i : Fin 4, L i (f x) • fieldDerivative period (standardDirection i) g x) =
      transportField period 3 (velocityMap L ∘ f) g := by
    funext x
    simp only [transportField, Finset.sum_apply, Function.comp_apply, velocityMap_apply]
  rw [← heq]
  exact transportBilinear_ae period hs L hL u v f g hu hv hg

/-- On genuine smooth representatives the bounded Sobolev commutator is exactly the classical derivative commutator. -/
theorem externalCommutator_ae {s : ℕ} (hs : 6 ≤ s) (n : ℕ) (w : Fin n → Fin 4) (hn : n+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (value period (externalCommutator period hs n w hn L hL u v) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      transportCommutator period w (velocityMap L ∘ f) g := by
  let b := velocityMap L ∘ f
  have hb := postcomp_smooth period (velocityMap L) f hf
  have hT := transport_ae_velocityMap period hs L hL u v f g hu hv hg
  have hfirst := wordAtLevel_ae period 6 n w hn (transportBilinear period hs L hL u v)
    (transportField period 3 b g) hT (transportField_smooth period b g hb hg)
  have hw := wordAtLevel_ae period 7 n w (by omega : n+7 ≤ s+1) v g hv hg
  have hsecond := transport_ae_velocityMap period (by norm_num : 6 ≤ 6) L hL
    (restrictOperator period (by omega : 7 ≤ s+1) u) (wordAtLevel period 7 n w (by omega) v)
    f (iteratedFieldDerivative period w g) hu hw (iteratedFieldDerivative_smooth period w g hg)
  rw [externalCommutator_apply]
  change ((valueOperator period 6) (_-_) : LiftDomain period → Vector3) =ᵐ[liftMeasure period] _
  rw [map_sub]
  filter_upwards [Lp.coeFn_sub (value period (wordAtLevel period 6 n w hn (transportBilinear period hs L hL u v)))
    (value period (transportBilinear period (by norm_num : 6 ≤ 6) L hL
      (restrictOperator period (by omega : 7 ≤ s+1) u) (wordAtLevel period 7 n w (by omega) v))), hfirst,hsecond]
    with x hx h1 h2
  simp only [Pi.sub_apply] at hx
  exact hx.trans (by rw [h1,h2]; rfl)

omit [Fact (0 < period)] in
/-- The classical external transport commutator is smooth for smooth fields. -/
theorem transportCommutator_smooth {n : ℕ} (w : Fin n → Fin 4)
    (b : LiftDomain period → EulerSobolev.Domain 4) (g : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (transportCommutator period w b g) x) := by
  intro x
  exact (iteratedFieldDerivative_smooth period w (transportField period 3 b g)
    (transportField_smooth period b g hb hg) x).sub
    (transportField_smooth period b (iteratedFieldDerivative period w g) hb (iteratedFieldDerivative_smooth period w g hg) x)

/-- The actual Sobolev commutator norm equals the source's classical H⁶ norm whenever smooth representatives are available. -/
theorem externalCommutator_sumNorm {s : ℕ} (hs : 6 ≤ s) (n : ℕ) (w : Fin n → Fin 4) (hn : n+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    sumNorm period (externalCommutator period hs n w hn L hL u v) =
      liftSobolevNorm period 6 (transportCommutator period w (velocityMap L ∘ f) g) :=
  sumNorm_eq_classical period _ _ (externalCommutator_ae period hs n w hn L hL u v f g hu hv hf hg)
    (transportCommutator_smooth period w _ g (postcomp_smooth period (velocityMap L) f hf) hg)

end EulerSobolevTransportCommutator
end
end EulerChunkUnit

section EulerChunkUnit

/-! The fixed-base transport commutator estimate with only H⁶ velocity norms. -/

noncomputable section

namespace EulerBaseTransportL2

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolev EulerMetricTransport EulerTransportDerivatives
  EulerH6Nonlinear EulerVectorCylinder EulerBaseTransportCommutator EulerExternalTransportCommutator
  EulerFunctionalVelocity EulerMixedH5Product
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The base transport constant depends only on the fixed Sobolev index and cylinder period. -/
def baseTransportConstant : ℝ := (4*63*5460*1365 : ℝ)*mixedConstant period

theorem baseTransportConstant_nonneg : 0 ≤ baseTransportConstant period :=
  mul_nonneg (by norm_num) (mixedConstant_nonneg period)

/-- The gradient H⁵ sum is controlled by the actual H⁶ norm with a fixed combinatorial factor. -/
theorem gradientFive_le_six {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : LiftDomain period → F) : gradientFiveNorm period f ≤ 5460*liftSobolevNorm period 6 f := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => derivative_H5_le_H6 period i f)
  exact h.trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- Summing actual L² fields respects the sum of their finite L² norms. -/
theorem fieldL2_sum_le {ι F : Type*} [NormedAddCommGroup F] (S : Finset ι)
    (f : ι → LiftDomain period → F) (hf : ∀ i ∈ S, MemLp (f i) 2 (liftMeasure period)) :
    (eLpNorm (∑ i ∈ S, f i) 2 (liftMeasure period)).toReal ≤
      ∑ i ∈ S, (eLpNorm (f i) 2 (liftMeasure period)).toReal := by
  have he := eLpNorm_sum_le (fun i hi => (hf i hi).aestronglyMeasurable) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hfin : (∑ i ∈ S, eLpNorm (f i) 2 (liftMeasure period)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr (fun i hi => (hf i hi).eLpNorm_ne_top)
  have h := ENNReal.toReal_mono hfin he
  rw [ENNReal.toReal_sum (fun i hi => (hf i hi).eLpNorm_ne_top)] at h
  exact h

/-- The literal transport commutator through six base derivatives is in L² and bounded using only the two H⁶ norms. -/
theorem transport_base_L2 {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (f g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ a : Fin j → Fin 4, MemLp (iteratedFieldDerivative period a f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ a : Fin j → Fin 4, MemLp (iteratedFieldDerivative period a g) 2 (liftMeasure period)) :
    MemLp (transportCommutator period w (velocityMap L ∘ f) g) 2 (liftMeasure period) ∧
    (eLpNorm (transportCommutator period w (velocityMap L ∘ f) g) 2 (liftMeasure period)).toReal ≤
      baseTransportConstant period * liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
  let h := fun i : Fin 4 => scalarCommutator period w (L i ∘ f) (fieldDerivative period (standardDirection i) g)
  have hs (i : Fin 4) := scalarCommutator_bound period hn w (L i ∘ f) (fieldDerivative period (standardDirection i) g)
    (postcomp_smooth period (L i) f hf) (fieldDerivative_smooth period _ g hg)
    (fun j hj a => postcomp_word_memLp period hj (L i) f hf (fun r _ b => hfL r b) a)
    (fun j _ a => derivative_all_memLp period g hgL i j a)
  have hgrad (i : Fin 4) : gradientFiveNorm period (L i ∘ f) ≤ 5460*liftSobolevNorm period 6 f :=
    (gradientFive_le_six period (L i ∘ f)).trans (mul_le_mul_of_nonneg_left
      (postcomp_sobolevNorm_le period 6 (L i) (hL i) f hf (fun j _ a => hfL j a)) (by norm_num))
  have hp : (2 : ℝ)^n-1 ≤ 63 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    norm_num at h
    linarith
  have hcoef := mul_le_mul_of_nonneg_right hp (mixedConstant_nonneg period)
  have hb (i : Fin 4) : (eLpNorm (h i) 2 (liftMeasure period)).toReal ≤
      (63*5460*1365*mixedConstant period)*liftSobolevNorm period 6 f*liftSobolevNorm period 6 g := by
    have h1 := mul_le_mul hcoef (hgrad i) (gradientFiveNorm_nonneg period (L i ∘ f))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 63) (mixedConstant_nonneg period))
    have h2 := mul_le_mul h1 (derivative_H5_le_H6 period i g) (liftSobolevNorm_nonneg period 5 _)
      (mul_nonneg (mul_nonneg (by norm_num) (mixedConstant_nonneg period))
        (mul_nonneg (by norm_num) (liftSobolevNorm_nonneg period 6 f)))
    exact (hs i).2.trans (h2.trans_eq (by ring))
  have heq : transportCommutator period w (velocityMap L ∘ f) g = ∑ i : Fin 4, h i := by
    rw [transportCommutator_eq_sum period w (velocityMap L ∘ f) g (postcomp_smooth period (velocityMap L) f hf) hg]
    rfl
  rw [heq]
  refine ⟨memLp_finsetSum' Finset.univ (fun i _ => (hs i).1), ?_⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ => hb i)
  exact (fieldL2_sum_le period Finset.univ h (fun i _ => (hs i).1)).trans
    (hsum.trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; unfold baseTransportConstant; ring))

end EulerBaseTransportL2
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine metric transport energy on finite Sobolev fields, obtained by smooth convolution limits. -/

noncomputable section

namespace EulerSobolevMetricTransport

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace EulerSobolevL2Product
  EulerSobolevTransport EulerMollifierRepresentative EulerCylinderGradient
open scoped Topology ContDiff ENNReal NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Actual lifted transport is a bounded map H¹→L² for each fixed Hq velocity, q≥3. -/
def transportOperator {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3)
    (z : SobolevSpace period q) : SobolevSpace period 1 →L[ℝ] LiftL2 period :=
  ∑ i : Fin 4, (scalarProductBilinear period hq (velocityComponents κ m i) z).comp
    ((valueOperator period 0).comp (derivativeOperator period 0 i))

/-- The Sobolev transport operator is the literal sum of coefficient-times-coordinate-derivative products. -/
theorem transportOperator_apply {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3)
    (z : SobolevSpace period q) (e : SobolevSpace period 1) :
    transportOperator period hq κ m z e = ∑ i : Fin 4,
      scalarProduct period hq (velocityComponents κ m i) z
        (value period (derivativeOperator period 0 i e)) := by
  simp only [transportOperator, sum_apply, ContinuousLinearMap.comp_apply, scalarProductBilinear_apply]
  rfl

/-- A smooth representative of an actual H¹ class has its full classical gradient in L². -/
theorem representative_fderiv_memLp (e : SobolevSpace period 1)
    (g : LiftDomain period → Vector3)
    (he : (value period e : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    MemLp (fun x => fderiv ℝ (localFieldLift period g x) 0) 2 (liftMeasure period) := by
  apply fieldFDeriv_memLp_of_coordinates period g hg
  intro i
  exact (Lp.memLp _).ae_eq (EulerStrongSmoothJet.translation_derivative_ae period (standardDirection i)
    (value period e) (value period (derivativeOperator period 0 i e)) g he hg
    (derivativeOperator_hasDerivAt period i e))

/-- On any actual smooth representative, Sobolev transport equals the genuine classical lifted differential expression. -/
theorem transportOperator_eq_representative {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3)
    (z : SobolevSpace period q) (e : SobolevSpace period 1) (g : LiftDomain period → Vector3)
    (he : (value period e : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hDg : MemLp (fun x => fderiv ℝ (localFieldLift period g x) 0) 2 (liftMeasure period))
    (B : ℝ≥0) (hzB : ∀ᵐ x ∂liftMeasure period, ‖value period z x‖ ≤ B) :
    transportOperator period hq κ m z e =
      EulerRepresentativeMetricEvolution.liftedTransport period κ m g (value period z) hDg B hzB := by
  rw [transportOperator_apply]
  apply Lp.ext
  have hd (i : Fin 4) := EulerStrongSmoothJet.translation_derivative_ae period (standardDirection i)
    (value period e) (value period (derivativeOperator period 0 i e)) g he hg
    (derivativeOperator_hasDerivAt period i e)
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 4 =>
    scalarProduct period hq (velocityComponents κ m i) z (value period (derivativeOperator period 0 i e))),
    ae_all_iff.mpr (fun i => scalarProduct_ae period hq (velocityComponents κ m i) z
      (value period (derivativeOperator period 0 i e))), ae_all_iff.mpr hd,
    EulerRepresentativeMetricEvolution.liftedTransport_ae period κ m g (value period z) hDg B hzB]
    with x hsum hprod hder htrans
  simp only [Finset.sum_apply] at hsum
  rw [hsum, htrans, ← velocityComponents_direction κ m (value period z x), map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [hprod i, hder i, map_smul]
  rfl

/-- Metric transport cancellation extends from actual smooth convolutions to every H¹ field. -/
theorem metric_transport_bound {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3)
    (K : SmoothCoefficient period) (z : SobolevSpace period q) (e : SobolevSpace period 1)
    (hsym : ∀ x v w, ⟪K.coefficient x v, w⟫_ℝ = ⟪v, K.coefficient x w⟫_ℝ)
    (hz : value period z ∈ divergenceFreeSpace period κ m)
    (B : ℝ≥0) (hzB : ∀ᵐ x ∂liftMeasure period, ‖value period z x‖ ≤ B) :
    |⟪K.operator (value period e), transportOperator period hq κ m z e⟫_ℝ| ≤
      (1 / 2 : ℝ) * K.firstBound * ((|κ| + ‖m‖) * B) * ‖value period e‖ ^ 2 := by
  let E := fun n => sobolevMollifier period 1 n e
  let g := fun n => smoothMollifier period n (value period e)
  have hE := sobolevMollifier_tendsto period e
  have hEv := (valueOperator period 1).continuous.continuousAt.tendsto.comp hE
  have hT := (transportOperator period hq κ m z).continuous.continuousAt.tendsto.comp hE
  have hK := K.operator.continuous.continuousAt.tendsto.comp hEv
  have hleft := (hK.inner (𝕜 := ℝ) hT).abs
  have hright := (hEv.norm.pow 2).const_mul
    ((1 / 2 : ℝ) * K.firstBound * ((|κ| + ‖m‖) * B))
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  have hrep := sobolevMollifier_representative period n e
  have hg := smoothMollifier_smooth period n (value period e)
  have hDg := representative_fderiv_memLp period (E n) (g n) hrep hg
  have heq := transportOperator_eq_representative period hq κ m z (E n) (g n) hrep hg hDg B hzB
  change |⟪K.operator (value period (E n)), transportOperator period hq κ m z (E n)⟫_ℝ| ≤ _
  rw [heq]
  exact EulerRepresentativeMetricEvolution.metric_transport_inner_bound period κ m K.coefficient K.measurable
    (value period (E n)) (g n) (value period z) hrep K.smooth hg hDg hsym hz
    K.bound K.firstBound B K.norm_bound K.norm_first hzB

end EulerSobolevMetricTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine transport as a bounded bilinear map from Sobolev velocity and an H¹ transported field into L². -/

noncomputable section

namespace EulerTransportL2Bilinear

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerMetricTransport EulerTransportDerivatives EulerSobolevL2Product EulerSobolevTransport
  EulerFunctionalVelocity EulerH6Nonlinear EulerSobolevMetricTransport
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual product of a bounded Sobolev velocity with the genuine first derivatives of an H¹ field. -/
def transportL2Bilinear {q : ℕ} (hq : 3 ≤ q) (L : Fin 4 → Vector3 →L[ℝ] ℝ) :
    SobolevSpace period q →L[ℝ] SobolevSpace period 1 →L[ℝ] LiftL2 period :=
  ∑ i : Fin 4, (scalarProductBilinear period hq (L i)).bilinearComp
    (ContinuousLinearMap.id ℝ (SobolevSpace period q)) ((valueOperator period 0).comp (derivativeOperator period 0 i))

/-- Transport is the sum of its four literal scalar-times-derivative L² products. -/
theorem transportL2Bilinear_apply {q : ℕ} (hq : 3 ≤ q) (L : Fin 4 → Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (e : SobolevSpace period 1) :
    transportL2Bilinear period hq L u e = ∑ i : Fin 4,
      scalarProduct period hq (L i) u (value period (derivativeOperator period 0 i e)) := by
  simp only [transportL2Bilinear, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, scalarProductBilinear_apply]
  rfl

/-- On the actual lifted velocity coefficients, this is exactly the operator used in metric transport cancellation. -/
theorem transportL2Bilinear_eq_metric {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3)
    (u : SobolevSpace period q) (e : SobolevSpace period 1) :
    transportL2Bilinear period hq (velocityComponents κ m) u e = transportOperator period hq κ m u e := by
  rw [transportL2Bilinear_apply, transportOperator_apply]

/-- The bilinear L² transport agrees almost everywhere with the actual classical directional transport. -/
theorem transportL2Bilinear_ae {q : ℕ} (hq : 3 ≤ q) (L : Fin 4 → Vector3 →L[ℝ] ℝ)
    (u : SobolevSpace period q) (e : SobolevSpace period 1) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (he : (value period e : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (transportL2Bilinear period hq L u e : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      transportField period 3 (velocityMap L ∘ f) g := by
  rw [transportL2Bilinear_apply]
  have hi (i : Fin 4) :
      (scalarProduct period hq (L i) u (value period (derivativeOperator period 0 i e)) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
        (fun x => L i (f x) • fieldDerivative period (standardDirection i) g x) := by
    have hd := EulerStrongSmoothJet.translation_derivative_ae period (standardDirection i)
      (value period e) (value period (derivativeOperator period 0 i e)) g he hg
      (derivativeOperator_hasDerivAt period i e)
    filter_upwards [scalarProduct_ae period hq (L i) u (value period (derivativeOperator period 0 i e)), hu, hd]
      with x hx hux hdx
    exact hx.trans (by rw [hux,hdx])
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun i : Fin 4 =>
    scalarProduct period hq (L i) u (value period (derivativeOperator period 0 i e))), ae_all_iff.mpr hi]
    with x hx hall
  simp only [Finset.sum_apply] at hx
  change _ = ∑ i : Fin 4, L i (f x) • fieldDerivative period (standardDirection i) g x
  exact hx.trans (Finset.sum_congr rfl (fun i _ => hall i))

end EulerTransportL2Bilinear
end
end EulerChunkUnit

section EulerChunkUnit

/-! Transfer of continuous real inequalities from actual smooth H∞ representatives to finite Sobolev fields. -/

noncomputable section

namespace EulerSmoothInequalityTransfer

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerMetricTransport EulerSobolevHeat
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every continuous inequality proved for actual smooth H∞ representatives passes to the genuine finite Sobolev space. -/
theorem binary_le_of_smooth {q : ℕ}
    (F G : SobolevSpace period q × SobolevSpace period q → ℝ) (hF : Continuous F) (hG : Continuous G)
    (hbound : ∀ (u v : SobolevSpace period q) (f g : LiftDomain period → Vector3),
      (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f →
      (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) →
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) →
      (∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) →
      (∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) →
      F (u,v) ≤ G (u,v)) (u v : SobolevSpace period q) : F (u,v) ≤ G (u,v) := by
  let U : ℕ → SobolevSpace period q := fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n u)
  let V : ℕ → SobolevSpace period q := fun n => restrictOperator period (by omega : q ≤ q+3) (smoothApprox period q n v)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto V Filter.atTop (𝓝 v) := smoothApprox_tendsto period v
  have hp : Filter.Tendsto (fun n => (U n,V n)) Filter.atTop (𝓝 (u,v)) := hU.prodMk_nhds hV
  have hleft : Filter.Tendsto (fun n => F (U n,V n)) Filter.atTop (𝓝 (F (u,v))) := (hF.tendsto (u,v)).comp hp
  have hright : Filter.Tendsto (fun n => G (U n,V n)) Filter.atTop (𝓝 (G (u,v))) := (hG.tendsto (u,v)).comp hp
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  exact hbound (U n) (V n) f g hf hg hfs hgs hfL hgL

end EulerSmoothInequalityTransfer
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine base transport commutator on finite Sobolev fields, with an H⁶-only bound. -/

noncomputable section

namespace EulerSobolevBaseCommutator

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerMetricTransport EulerTransportDerivatives EulerSobolevL2Product EulerSobolevTransport
  EulerFunctionalVelocity EulerH6Nonlinear EulerSobolevTransportCommutator EulerSobolevWordLevel
  EulerTransportL2Bilinear EulerBaseTransportL2 EulerSmoothInequalityTransfer EulerExternalTransportCommutator
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

local instance baseCommGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance baseCommSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual base derivative commutator, evaluated in L² on its genuine H⁷ domain. -/
def baseCommutator (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    SobolevSpace period 7 →L[ℝ] SobolevSpace period 7 →L[ℝ] LiftL2 period :=
  ((ContinuousLinearMap.compL ℝ (SobolevSpace period 7) (SobolevSpace period 6) (LiftL2 period)
    ((valueOperator period 0).comp (wordAtLevel period 0 r w (by omega : r+0 ≤ 6)))).comp
      (transportBilinear period (by norm_num : 6 ≤ 6) L hL)) -
  (transportL2Bilinear period (by norm_num : 3 ≤ 7) L).bilinearComp
    (ContinuousLinearMap.id ℝ (SobolevSpace period 7)) (wordAtLevel period 1 r w (by omega : r+1 ≤ 7))

/-- The actual operands of the finite-Sobolev base commutator. -/
theorem baseCommutator_apply (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period 7) :
    baseCommutator period r hr w L hL u v =
      value period (wordAtLevel period 0 r w (by omega : r+0 ≤ 6) (transportBilinear period (by norm_num : 6 ≤ 6) L hL u v)) -
        transportL2Bilinear period (by norm_num : 3 ≤ 7) L u (wordAtLevel period 1 r w (by omega : r+1 ≤ 7) v) := rfl

/-- Its actual L² representative is the literal classical base derivative commutator. -/
theorem baseCommutator_ae (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period 7) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (baseCommutator period r hr w L hL u v : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      transportCommutator period w (velocityMap L ∘ f) g := by
  let b := velocityMap L ∘ f
  have hb := EulerVectorCylinder.postcomp_smooth period (velocityMap L) f hf
  have ht := transport_ae_velocityMap period (by norm_num : 6 ≤ 6) L hL u v f g hu hv hg
  have hfirst := wordAtLevel_ae period 0 r w (by omega : r+0 ≤ 6)
    (transportBilinear period (by norm_num : 6 ≤ 6) L hL u v) (transportField period 3 b g) ht
    (transportField_smooth period b g hb hg)
  have hw := wordAtLevel_ae period 1 r w (by omega : r+1 ≤ 7) v g hv hg
  have hsecond := transportL2Bilinear_ae period (by norm_num : 3 ≤ 7) L u
    (wordAtLevel period 1 r w (by omega) v) f (iteratedFieldDerivative period w g) hu hw
    (iteratedFieldDerivative_smooth period w g hg)
  rw [baseCommutator_apply]
  filter_upwards [Lp.coeFn_sub
    (value period (wordAtLevel period 0 r w (by omega) (transportBilinear period (by norm_num : 6 ≤ 6) L hL u v)))
    (transportL2Bilinear period (by norm_num : 3 ≤ 7) L u (wordAtLevel period 1 r w (by omega) v)), hfirst,hsecond]
    with x hx h1 h2
  simp only [Pi.sub_apply] at hx
  exact hx.trans (by rw [h1,h2]; rfl)

/-- On actual smooth representatives, the base commutator has the H⁶-only norm bound. -/
theorem baseCommutator_smooth_bound (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period 7) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ a : Fin j → Fin 4, MemLp (iteratedFieldDerivative period a f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ a : Fin j → Fin 4, MemLp (iteratedFieldDerivative period a g) 2 (liftMeasure period)) :
    ‖baseCommutator period r hr w L hL u v‖ ≤ baseTransportConstant period *
      sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) u) *
        sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) v) := by
  have heq : ‖baseCommutator period r hr w L hL u v‖ =
      (eLpNorm (transportCommutator period w (velocityMap L ∘ f) g) 2 (liftMeasure period)).toReal := by
    simpa only [Lp.norm_def] using congrArg ENNReal.toReal
      (eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) (baseCommutator_ae period r hr w L hL u v f g hu hv hf hg))
  have h := (transport_base_L2 period hr w L hL f g hf hg hfL hgL).2
  rw [heq]
  conv_rhs => rw [sumNorm_eq_classical period (restrictOperator period (by norm_num : 6 ≤ 7) u) f hu hf,
    sumNorm_eq_classical period (restrictOperator period (by norm_num : 6 ≤ 7) v) g hv hg]
  exact h

/-- The genuine finite-Sobolev base commutator satisfies the same H⁶-only estimate, with no smoothness hypothesis. -/
theorem baseCommutator_bound (r : ℕ) (hr : r ≤ 6) (w : Fin r → Fin 4)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period 7) :
    ‖baseCommutator period r hr w L hL u v‖ ≤ baseTransportConstant period *
      sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) u) *
        sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) v) := by
  have hS : Continuous (fun u : SobolevSpace period 7 => sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) u)) :=
    (continuous_sumNorm period 6).comp (restrictOperator period (by norm_num : 6 ≤ 7)).continuous
  exact binary_le_of_smooth period
    (fun p => ‖baseCommutator period r hr w L hL p.1 p.2‖)
    (fun p => baseTransportConstant period * sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) p.1) *
      sumNorm period (restrictOperator period (by norm_num : 6 ≤ 7) p.2))
    (baseCommutator period r hr w L hL).continuous₂.norm
    (((hS.comp continuous_fst).const_mul (baseTransportConstant period)).mul (hS.comp continuous_snd))
    (fun a b f g ha hb hf hg hfL hgL => baseCommutator_smooth_bound period r hr w L hL a b f g ha hb hf hg hfL hgL) u v

end EulerSobolevBaseCommutator
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual finite-Sobolev external transport commutator satisfies the Gevrey radius-loss bound. -/

noncomputable section

namespace EulerSobolevTransportCommutator

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMetricTransport EulerH6Pressure EulerPacketWeights
  EulerSobolevGevreyOperators EulerSobolevWordLevel EulerSobolevTransport EulerSobolevL2Product
  EulerFunctionalVelocity EulerH6Nonlinear EulerVectorCylinder EulerExternalTransportCommutator
  EulerSobolevGevreyProduct EulerSobolevHeat
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

local instance weightedCommGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance weightedCommSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual finite weighted derivative-loss norm. -/
def weightedLoss {s : ℕ} (q N : ℕ) (ρ : ℝ) (u : SobolevSpace period s) : ℝ :=
  ∑ n ∈ Finset.range (N+1), (n : ℝ)*weight ρ n*blockNorm period (toJet period u) q n

theorem weightedLoss_nonneg {s : ℕ} (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ) (u : SobolevSpace period s) :
    0 ≤ weightedLoss period q N ρ u :=
  Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (weight_pos hρ n).le) (blockNorm_nonneg _)

/-- Continuity of the actual finite loss norm. -/
theorem continuous_weightedLoss {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) :
    Continuous (weightedLoss period (s := s) q N ρ) := by
  apply continuous_finsetSum
  intro n hn
  exact (continuous_blockNorm period (by have := Finset.mem_range.mp hn; omega : n+q ≤ s)).const_mul _

/-- Exact identification of weighted complete-Sobolev blocks with classical representative norms. -/
theorem weightedNorm_eq_classical {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ)
    (u : SobolevSpace period s) (f : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    weightedNorm period q N ρ u = ∑ n ∈ Finset.range (N+1), weight ρ n*wordSobolevNorm period q n f := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [blockNorm_eq_classical period (toJet period u) (by have := Finset.mem_range.mp hn; omega) f hu hf]

/-- The same exact identification for the derivative-loss norm. -/
theorem weightedLoss_eq_classical {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ)
    (u : SobolevSpace period s) (f : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    weightedLoss period q N ρ u = ∑ n ∈ Finset.range (N+1), (n : ℝ)*weight ρ n*wordSobolevNorm period q n f := by
  apply Finset.sum_congr rfl
  intro n hn
  rw [blockNorm_eq_classical period (toJet period u) (by have := Finset.mem_range.mp hn; omega) f hu hf]

/-- Weighted sum of the genuine H⁶ external transport commutators. -/
def weightedCommutatorNorm {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) : ℝ :=
  ∑ n : Fin (N+1), weight ρ n.val * ∑ w : Fin n.val → Fin 4,
    sumNorm period (externalCommutator period hs n.val w (by have := n.isLt; omega) L hL u v)

/-- The weighted commutator expression is continuous in its actual finite-Sobolev inputs. -/
theorem continuous_weightedCommutatorNorm {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    Continuous (fun p : SobolevSpace period (s+1) × SobolevSpace period (s+1) =>
      weightedCommutatorNorm period hs N hN ρ L hL p.1 p.2) := by
  apply continuous_finsetSum
  intro n _
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro w _
  exact (continuous_sumNorm period 6).comp
    (externalCommutator period hs n.val w (by have := n.isLt; omega) L hL).continuous₂

/-- The external commutator bound for actual smooth representatives depends only on derivatives inside the energy cutoff. -/
theorem weightedCommutator_smooth_bound {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    weightedCommutatorNorm period hs N hN ρ L hL u v ≤
      (4*productConstant period 3)*ρ⁻¹*weightedNorm period 6 N ρ u*weightedLoss period 6 N ρ v := by
  let b := velocityMap L ∘ f
  have hb := postcomp_smooth period (velocityMap L) f hf
  have hbL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (le_refl j) (velocityMap L) f hf (fun r _ a => hfL r a) w
  have heq : weightedCommutatorNorm period hs N hN ρ L hL u v =
      ∑ n ∈ Finset.range (N+1), weight ρ n*transportCommutatorNorm period n b g := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro n _
    congr 1
    apply Finset.sum_congr rfl
    intro w _
    exact externalCommutator_sumNorm period hs n.val w (by have := n.isLt; omega) L hL u v f g hu hv hf hg
  rw [heq, weightedNorm_eq_classical period 6 N (by omega) ρ u f hu hf,
    weightedLoss_eq_classical period 6 N (by omega) ρ v g hv hg]
  have ht := transportCommutator_weighted_bound period N ρ hρ b g hb hg hbL hgL
  have hbnd : (∑ n ∈ Finset.range (N+1), weight ρ n*wordSobolevNorm period 6 n b) ≤
      4 * ∑ n ∈ Finset.range (N+1), weight ρ n*wordSobolevNorm period 6 n f := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun n _ =>
      (mul_le_mul_of_nonneg_left (velocityMap_word_bound period 6 n L hL f hf hfL) (weight_pos hρ n).le).trans_eq (by ring)
  have hz : 0 ≤ ∑ n ∈ Finset.range (N+1), (n : ℝ)*weight ρ n*wordSobolevNorm period 6 n g :=
    Finset.sum_nonneg fun n _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (weight_pos hρ n).le)
      (wordSobolevNorm_nonneg period 6 n g)
  have hcoef : 0 ≤ productConstant period 3*ρ⁻¹ := mul_nonneg (productConstant_nonneg period 3) (inv_nonneg.mpr hρ.le)
  exact ht.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbnd hcoef) hz).trans_eq (by ring))

/-- The genuine finite-Sobolev external transport commutator has the cutoff-independent radius-loss bound.
One additional derivative is used only to define the individual terms; it does not occur in the bound. -/
theorem weightedCommutator_bound {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    weightedCommutatorNorm period hs N hN ρ L hL u v ≤
      (4*productConstant period 3)*ρ⁻¹*weightedNorm period 6 N ρ u*weightedLoss period 6 N ρ v := by
  let U : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n u)
  let V : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n v)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto V Filter.atTop (𝓝 v) := smoothApprox_tendsto period v
  have hpairs : Filter.Tendsto (fun n => (U n,V n)) Filter.atTop (𝓝 (u,v)) := hU.prodMk_nhds hV
  have hC : Filter.Tendsto
      (fun p : SobolevSpace period (s+1) × SobolevSpace period (s+1) => weightedCommutatorNorm period hs N hN ρ L hL p.1 p.2)
      (𝓝 (u,v)) (𝓝 (weightedCommutatorNorm period hs N hN ρ L hL u v)) :=
    (continuous_weightedCommutatorNorm period hs N hN ρ L hL).tendsto (u,v)
  have hleft := hC.comp hpairs
  have hW : Continuous (weightedNorm period (s := s+1) 6 N ρ) := continuous_weighted_blockNorm period N (by omega) ρ
  have hY : Continuous (weightedLoss period (s := s+1) 6 N ρ) := continuous_weightedLoss period 6 N (by omega) ρ
  have hright : Filter.Tendsto (fun n => (4*productConstant period 3)*ρ⁻¹*weightedNorm period 6 N ρ (U n)*weightedLoss period 6 N ρ (V n))
      Filter.atTop (𝓝 ((4*productConstant period 3)*ρ⁻¹*weightedNorm period 6 N ρ u*weightedLoss period 6 N ρ v)) :=
    ((hW.tendsto u |>.comp hU).const_mul ((4*productConstant period 3)*ρ⁻¹)).mul (hY.tendsto v |>.comp hV)
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  exact weightedCommutator_smooth_bound period hs N hN ρ hρ L hL (U n) (V n) f g hf hg hfs hgs hfL hgL

end EulerSobolevTransportCommutator
end
end EulerChunkUnit

section EulerChunkUnit

/-! Finite sums of genuine Hilbert metric energies, with viscosity and explicit norm comparison. -/

noncomputable section

namespace EulerFiniteMetricEnergy

open InnerProductSpace Real EulerMetricEnergyEvolution
open scoped Topology

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The square of the Hilbert norm of a finite family. -/
def familySquaredNorm (v : ι → H) : ℝ := ∑ i, ‖v i‖ ^ 2

/-- The Hilbert norm of a finite family, expressed without choosing a product-space model. -/
def familyNorm (v : ι → H) : ℝ := √(familySquaredNorm v)

/-- The actual sum of metric quadratic energies of a finite family. -/
def familyEnergy (K : H →L[ℝ] H) (v : ι → H) : ℝ := ∑ i, ⟪K (v i), v i⟫_ℝ

/-- The source's square root of the sum of all base-word metric energies. -/
def familyMetricNorm (K : H →L[ℝ] H) (v : ι → H) : ℝ := √(familyEnergy K v)

omit [InnerProductSpace ℝ H] in
theorem familySquaredNorm_nonneg (v : ι → H) : 0 ≤ familySquaredNorm v :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

omit [InnerProductSpace ℝ H] in
theorem familyNorm_nonneg (v : ι → H) : 0 ≤ familyNorm v := sqrt_nonneg _

omit [InnerProductSpace ℝ H] in
theorem familyNorm_sq (v : ι → H) : familyNorm v ^ 2 = familySquaredNorm v :=
  sq_sqrt (familySquaredNorm_nonneg v)

omit [InnerProductSpace ℝ H] in
/-- Cauchy-Schwarz for the actual component norms of two finite Hilbert families. -/
theorem family_cauchy_schwarz (v w : ι → H) :
    (∑ i, ‖v i‖ * ‖w i‖) ≤ familyNorm v * familyNorm w :=
  Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i => ‖v i‖) (fun i => ‖w i‖)

omit [InnerProductSpace ℝ H] in
/-- The root-of-squares norm is bounded by the sum of component norms. -/
theorem familyNorm_le_sum_norm (v : ι → H) : familyNorm v ≤ ∑ i, ‖v i‖ := by
  apply Real.sqrt_le_iff.mpr
  exact ⟨Finset.sum_nonneg (fun i _ => norm_nonneg (v i)),
    Finset.sum_sq_le_sq_sum_of_nonneg (fun i _ => norm_nonneg (v i))⟩

omit [InnerProductSpace ℝ H] in
/-- The reverse finite-dimensional comparison has only the fixed square-root cardinality loss. -/
theorem sum_norm_le_card_sqrt_familyNorm (v : ι → H) :
    (∑ i, ‖v i‖) ≤ √(Fintype.card ι : ℝ) * familyNorm v := by
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, familyNorm, familySquaredNorm]
    using Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => ‖v i‖)

/-- Pointwise operator coercivity sums exactly over a finite family. -/
theorem familyEnergy_coercive (K : H →L[ℝ] H) (v : ι → H) (c : ℝ)
    (hK : ∀ u, c ^ 2 * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ) :
    c ^ 2 * familySquaredNorm v ≤ familyEnergy K v := by
  simpa only [familySquaredNorm, familyEnergy, Finset.mul_sum] using
    Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hK (v i))

/-- The metric energy has the exact operator-norm upper bound. -/
theorem familyEnergy_upper (K : H →L[ℝ] H) (v : ι → H) :
    familyEnergy K v ≤ ‖K‖ * familySquaredNorm v := by
  unfold familyEnergy familySquaredNorm
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ‖K (v i)‖ * ‖v i‖ := real_inner_le_norm _ _
    _ ≤ (‖K‖ * ‖v i‖) * ‖v i‖ :=
      mul_le_mul_of_nonneg_right (K.le_opNorm _) (norm_nonneg _)
    _ = _ := by ring

/-- Coercivity makes the root-of-sum metric norm uniformly equivalent to the finite Hilbert norm. -/
theorem familyMetricNorm_lower (K : H →L[ℝ] H) (v : ι → H) (c : ℝ) (hc : 0 ≤ c)
    (hK : ∀ u, c ^ 2 * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ) :
    c * familyNorm v ≤ familyMetricNorm K v := by
  have hl := familyEnergy_coercive K v c hK
  have hq : 0 ≤ familyEnergy K v :=
    (mul_nonneg (sq_nonneg c) (familySquaredNorm_nonneg v)).trans hl
  have hsq := sq_sqrt hq
  have hn := familyNorm_sq v
  have hE := sqrt_nonneg (familyEnergy K v)
  have hN := mul_nonneg hc (familyNorm_nonneg v)
  change c * familyNorm v ≤ √(familyEnergy K v)
  nlinarith

/-- The upper metric comparison is independent of the number of external derivatives. -/
theorem familyMetricNorm_upper (K : H →L[ℝ] H) (v : ι → H) :
    familyMetricNorm K v ≤ √‖K‖ * familyNorm v := by
  exact (sqrt_le_sqrt (familyEnergy_upper K v)).trans_eq
    (sqrt_mul (norm_nonneg K) (familySquaredNorm v))

/-- The exact derivative of the finite quadratic energy for a transport-pressure-heat system. -/
theorem family_energy_hasDerivAt (K : ℝ → H →L[ℝ] H) (e : ι → ℝ → H)
    (t ν : ℝ) (K' : H →L[ℝ] H) (e' transport pressure forcing lap : ι → H)
    (hK : HasDerivAt K K' t) (he : ∀ i, HasDerivAt (e i) (e' i) t)
    (hsym : ∀ v w, ⟪K t v, w⟫_ℝ = ⟪v, K t w⟫_ℝ)
    (heq : ∀ i, e' i + transport i + pressure i = forcing i + ν • lap i)
    (hp : ∀ i, ⟪K t (e i t), pressure i⟫_ℝ = 0) :
    HasDerivAt (fun s => familyEnergy (K s) (fun i => e i s))
      (∑ i, (⟪K' (e i t), e i t⟫_ℝ + 2 * ⟪K t (e i t), forcing i + ν • lap i⟫_ℝ -
        2 * ⟪K t (e i t), transport i⟫_ℝ)) t :=
  HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    metric_energy_evolution K (e i) t K' (e' i) (transport i) (pressure i)
      (forcing i + ν • lap i) hK (he i) hsym (heq i) (hp i))

/-- The finite energy estimate keeps forcing in the Hilbert sum norm and treats heat through its proved quadratic bound. -/
theorem family_energy_derivative_bound (K K' : H →L[ℝ] H)
    (e transport forcing lap : ι → H) (B C ν : ℝ)
    (hB : 0 ≤ B) (hν : 0 ≤ ν)
    (ht : ∀ i, |⟪K (e i), transport i⟫_ℝ| ≤ B * ‖e i‖ ^ 2)
    (hheat : ∀ i, ⟪K (e i), lap i⟫_ℝ ≤ C * ‖e i‖ ^ 2) :
    (∑ i, (⟪K' (e i), e i⟫_ℝ + 2 * ⟪K (e i), forcing i + ν • lap i⟫_ℝ -
      2 * ⟪K (e i), transport i⟫_ℝ)) ≤
      (‖K'‖ + 2 * B + 2 * ν * C) * familySquaredNorm e +
        2 * ‖K‖ * familyNorm e * familyNorm forcing := by
  have hcomp (i : ι) : ⟪K' (e i), e i⟫_ℝ + 2 * ⟪K (e i), forcing i + ν • lap i⟫_ℝ -
      2 * ⟪K (e i), transport i⟫_ℝ ≤
      (‖K'‖ + 2 * B + 2 * ν * C) * ‖e i‖ ^ 2 + 2 * ‖K‖ * (‖e i‖ * ‖forcing i‖) := by
    have hb := energy_derivative_bound K K' (e i) (transport i) (forcing i) B hB (ht i)
    have hh := mul_le_mul_of_nonneg_left (hheat i) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hν)
    rw [inner_add_right, real_inner_smul_right]
    nlinarith
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset ι)) => hcomp i)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  have hcs := mul_le_mul_of_nonneg_left (family_cauchy_schwarz e forcing)
    (show 0 ≤ 2 * ‖K‖ by positivity)
  change _ ≤ _ * familySquaredNorm e + _ at hs
  exact hs.trans (by dsimp [familySquaredNorm]; nlinarith)

/-- Regularized root energy for a finite family, with constants independent of its cardinality. -/
theorem family_regularized_energy_evolution (K : ℝ → H →L[ℝ] H) (e : ι → ℝ → H)
    (t δ c B C ν : ℝ) (K' : H →L[ℝ] H) (e' transport pressure forcing lap : ι → H)
    (hδ : 0 < δ) (hc : 0 < c) (hB : 0 ≤ B) (hC : 0 ≤ C) (hν : 0 ≤ ν)
    (hcoercive : ∀ u, c ^ 2 * ‖u‖ ^ 2 ≤ ⟪K t u, u⟫_ℝ)
    (hK : HasDerivAt K K' t) (he : ∀ i, HasDerivAt (e i) (e' i) t)
    (hsym : ∀ v w, ⟪K t v, w⟫_ℝ = ⟪v, K t w⟫_ℝ)
    (heq : ∀ i, e' i + transport i + pressure i = forcing i + ν • lap i)
    (hp : ∀ i, ⟪K t (e i t), pressure i⟫_ℝ = 0)
    (ht : ∀ i, |⟪K t (e i t), transport i⟫_ℝ| ≤ B * ‖e i t‖ ^ 2)
    (hheat : ∀ i, ⟪K t (e i t), lap i⟫_ℝ ≤ C * ‖e i t‖ ^ 2) :
    deriv (fun s => √(familyEnergy (K s) (fun i => e i s) + δ ^ 2)) t ≤
      ((‖K'‖ + 2 * B + 2 * ν * C) / (2 * c ^ 2)) *
        √(familyEnergy (K t) (fun i => e i t) + δ ^ 2) +
      (‖K t‖ / c) * familyNorm forcing := by
  let v := fun i => e i t
  let E := √(familyEnergy (K t) v + δ ^ 2)
  have hcoer := familyEnergy_coercive (K t) v c hcoercive
  have hq : 0 ≤ familyEnergy (K t) v :=
    (mul_nonneg (sq_nonneg c) (familySquaredNorm_nonneg v)).trans hcoer
  have hE : 0 < E := sqrt_pos.mpr (by nlinarith)
  have hE2 : E ^ 2 = familyEnergy (K t) v + δ ^ 2 := sq_sqrt (by nlinarith)
  have hN2 := familyNorm_sq v
  have hN : familyNorm v ≤ E / c := by
    apply (le_div_iff₀ hc).mpr
    nlinarith [familyNorm_nonneg v]
  have hN2bound : familySquaredNorm v ≤ E ^ 2 / c ^ 2 := by
    rw [← hN2, ← div_pow]
    exact pow_le_pow_left₀ (familyNorm_nonneg v) hN 2
  have hdiff := family_energy_hasDerivAt K e t ν K' e' transport pressure forcing lap hK he hsym heq hp
  have hroot := HasDerivAt.sqrt (hdiff.add_const (δ ^ 2))
    (by nlinarith : familyEnergy (K t) v + δ ^ 2 ≠ 0)
  rw [hroot.deriv]
  change _ / (2 * E) ≤ _
  apply (div_le_iff₀ (by positivity : 0 < 2 * E)).mpr
  have hb := family_energy_derivative_bound (K t) K' v transport forcing lap B C ν hB hν ht hheat
  have h1 := mul_le_mul_of_nonneg_left hN2bound
    (show 0 ≤ ‖K'‖ + 2 * B + 2 * ν * C by positivity)
  have h2 := mul_le_mul_of_nonneg_left hN
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg (K t)))
      (familyNorm_nonneg forcing))
  calc
    _ ≤ (‖K'‖ + 2 * B + 2 * ν * C) * familySquaredNorm v +
        2 * ‖K t‖ * familyNorm v * familyNorm forcing := hb
    _ ≤ (‖K'‖ + 2 * B + 2 * ν * C) * (E ^ 2 / c ^ 2) +
        2 * ‖K t‖ * (E / c) * familyNorm forcing := by nlinarith
    _ = _ := by dsimp [E, v]; field_simp

end EulerFiniteMetricEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact identification of the source's base-Sobolev word sum and root metric energy. -/

noncomputable section

namespace EulerBaseWordMetric

open EulerLiftedGradientSpace EulerSpatialSobolevInverse EulerCylinderSobolev EulerFiniteMetricEnergy
open InnerProductSpace

/-- A base Sobolev word of any length at most s. -/
abbrev BaseWord (s : ℕ) := Σ n : Fin (s + 1), Fin n.val → Fin 4

variable (period : ℝ) [Fact (0 < period)]

/-- The finite family of actual strong derivatives indexed by all base Sobolev words. -/
def baseWordValues {s : ℕ} {f : LiftL2 period} (J : SpatialJet period standardDirection s f) :
    BaseWord s → LiftL2 period := fun w => J.word w.2

/-- The sigma-indexed family gives exactly the previously proved strong Sobolev sum norm. -/
theorem sum_baseWordValues_norm {s : ℕ} {f : LiftL2 period}
    (J : SpatialJet period standardDirection s f) :
    (∑ w : BaseWord s, ‖baseWordValues period J w‖) = J.sobolevNorm := by
  rw [SpatialJet.sobolevNorm_eq_sum_words]
  simp only [baseWordValues, Fintype.sum_sigma]
  exact Fin.sum_univ_eq_sum_range (fun n => ∑ w : Fin n → Fin 4, ‖J.word w‖) (s + 1)

/-- The number of base derivative words depends only on the fixed Sobolev index. -/
theorem card_baseWord (s : ℕ) : Fintype.card (BaseWord s) = ∑ n ∈ Finset.range (s + 1), 4 ^ n := by
  simp only [BaseWord, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun n => 4 ^ n) (s + 1)

/-- The source's root-of-sum metric energy for all base Sobolev words. -/
def baseWordMetricNorm {s : ℕ} {f : LiftL2 period} (K : LiftL2 period →L[ℝ] LiftL2 period)
    (J : SpatialJet period standardDirection s f) : ℝ := familyMetricNorm K (baseWordValues period J)

/-- The Sobolev sum is controlled by its metric root with a fixed base-word cardinality constant. -/
theorem sobolevNorm_le_baseWordMetric {s : ℕ} {f : LiftL2 period}
    (K : LiftL2 period →L[ℝ] LiftL2 period) (J : SpatialJet period standardDirection s f)
    (c : ℝ) (hc : 0 < c)
    (hK : ∀ u, c ^ 2 * ‖u‖ ^ 2 ≤ ⟪K u, u⟫_ℝ) :
    J.sobolevNorm ≤ (Real.sqrt (Fintype.card (BaseWord s) : ℝ) / c) * baseWordMetricNorm period K J := by
  rw [← sum_baseWordValues_norm period J]
  have hsum := sum_norm_le_card_sqrt_familyNorm (baseWordValues period J)
  have hmet := familyMetricNorm_lower K (baseWordValues period J) c hc.le hK
  have hn : familyNorm (baseWordValues period J) ≤ baseWordMetricNorm period K J / c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [baseWordMetricNorm, mul_comm] using hmet
  have hh := mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg (Fintype.card (BaseWord s) : ℝ))
  exact hsum.trans (hh.trans_eq (by ring))

/-- The metric root is controlled by the actual base Sobolev sum with no extra word-count factor. -/
theorem baseWordMetric_le_sobolevNorm {s : ℕ} {f : LiftL2 period}
    (K : LiftL2 period →L[ℝ] LiftL2 period) (J : SpatialJet period standardDirection s f) :
    baseWordMetricNorm period K J ≤ Real.sqrt ‖K‖ * J.sobolevNorm := by
  have h := familyMetricNorm_upper K (baseWordValues period J)
  have hn := familyNorm_le_sum_norm (baseWordValues period J)
  rw [sum_baseWordValues_norm period J] at hn
  exact h.trans (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))

end EulerBaseWordMetric
end
end EulerChunkUnit

section EulerChunkUnit

/-! Finite-word viscous energy for the actual lifted transport and projected-pressure equation. -/

noncomputable section

namespace EulerCylinderViscousEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerMetricTransport EulerSpatialSobolevInverse EulerCylinderSobolev
  EulerMetricHeatEnergy EulerFiniteMetricEnergy
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The exact coefficient left after absorbing half the variable-metric heat dissipation. -/
def heatEnergyConstant (K : SmoothCoefficient period) (c : ℝ) : ℝ :=
  2 * (K.firstBound : ℝ) ^ 2 / c ^ 2

/-- The actual transport metric correction for a bounded lifted velocity. -/
def transportEnergyConstant (K : SmoothCoefficient period) (κ : ℝ) (m : Vector3) (B : ℝ≥0) : ℝ :=
  (1 / 2 : ℝ) * K.firstBound * ((|κ| + ‖m‖) * B)

/-- The regularized root of a finite sum of actual cylinder word energies obeys the viscous estimate. -/
theorem finite_cylinder_viscous_energy {ι : Type*} [Fintype ι]
    (κ : ℝ) (m : Vector3) (K : ℝ → SmoothCoefficient period) (G : SmoothCoefficient period)
    (e : ι → ℝ → LiftL2 period) (t δ c ν : ℝ)
    (K' : LiftL2 period →L[ℝ] LiftL2 period)
    (e' p forcing : ι → LiftL2 period) (z : LiftL2 period)
    (J : ∀ i, SpatialJet period standardDirection 2 (e i t))
    (g : ι → LiftDomain period → Vector3)
    (hrep : ∀ i, (e i t : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g i)
    (hg : ∀ i x, ContDiff ℝ ∞ (localFieldLift period (g i) x))
    (hDg : ∀ i, MemLp (fun x => fderiv ℝ (localFieldLift period (g i) x) 0)
      2 (liftMeasure period))
    (hδ : 0 < δ) (hc : 0 < c) (hν : 0 ≤ ν)
    (hKt : HasDerivAt (fun s => (K s).operator) K' t)
    (het : ∀ i, HasDerivAt (e i) (e' i) t)
    (hsym : ∀ x v w, ⟪(K t).coefficient x v, w⟫_ℝ = ⟪v, (K t).coefficient x w⟫_ℝ)
    (hpos : ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪(K t).coefficient x v, v⟫_ℝ)
    (hKG : ∀ x v, (K t).coefficient x (G.coefficient x v) = v)
    (hediv : ∀ i, e i t ∈ divergenceFreeSpace period κ m)
    (hp : ∀ i, p i ∈ gradientSpace period κ m)
    (hz : z ∈ divergenceFreeSpace period κ m) (B : ℝ≥0)
    (hzB : ∀ᵐ x ∂liftMeasure period, ‖z x‖ ≤ B)
    (heq : ∀ i, e' i + EulerRepresentativeMetricEvolution.liftedTransport period κ m
        (g i) z (hDg i) B hzB + G.operator (p i) = forcing i + ν • jetLaplacian period (J i)) :
    deriv (fun s => √(familyEnergy (K s).operator (fun i => e i s) + δ ^ 2)) t ≤
      ((‖K'‖ + 2 * transportEnergyConstant period (K t) κ m B +
          2 * ν * heatEnergyConstant period (K t) c) / (2 * c ^ 2)) *
        √(familyEnergy (K t).operator (fun i => e i t) + δ ^ 2) +
      (((K t).bound : ℝ) / c) * familyNorm forcing := by
  let β := transportEnergyConstant period (K t) κ m B
  let C := heatEnergyConstant period (K t) c
  have hβ : 0 ≤ β := by dsimp [β, transportEnergyConstant]; positivity
  have hC : 0 ≤ C := by dsimp [C, heatEnergyConstant]; positivity
  have hcoer : ∀ u, c ^ 2 * ‖u‖ ^ 2 ≤ ⟪(K t).operator u, u⟫_ℝ :=
    coefficientOperator_coercive (K t).coefficient (K t).measurable
      (K t).bound (K t).norm_bound (c ^ 2) hpos
  have hsymL : ∀ v w, ⟪(K t).operator v, w⟫_ℝ = ⟪v, (K t).operator w⟫_ℝ :=
    coefficientOperator_inner_swap (K t).coefficient (K t).measurable
      (K t).bound (K t).norm_bound hsym
  have hpL (i : ι) : ⟪(K t).operator (e i t), G.operator (p i)⟫_ℝ = 0 :=
    metric_pressure_cancellation period κ m (K t).coefficient G.coefficient
      (K t).measurable G.measurable (K t).bound G.bound (K t).norm_bound G.norm_bound
      hsym hKG (hediv i) (hp i)
  have htL (i : ι) : |⟪(K t).operator (e i t),
      EulerRepresentativeMetricEvolution.liftedTransport period κ m (g i) z (hDg i) B hzB⟫_ℝ| ≤
      β * ‖e i t‖ ^ 2 :=
    EulerRepresentativeMetricEvolution.metric_transport_inner_bound period κ m (K t).coefficient
      (K t).measurable (e i t) (g i) z (hrep i) (K t).smooth (hg i) (hDg i) hsym hz
      (K t).bound (K t).firstBound B (K t).norm_bound (K t).norm_first hzB
  have hheat (i : ι) : ⟪(K t).operator (e i t), jetLaplacian period (J i)⟫_ℝ ≤ C * ‖e i t‖ ^ 2 := by
    have h := metric_heat_bound period (K t) (e i t) (J i) c hc hpos
    have hd : 0 ≤ ∑ j : Fin 4, ‖(J i).word (fun _ : Fin 1 => j)‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    dsimp [C, heatEnergyConstant]
    nlinarith [sq_nonneg c]
  have h := family_regularized_energy_evolution (fun s => (K s).operator) e t δ c β C ν K' e'
    (fun i => EulerRepresentativeMetricEvolution.liftedTransport period κ m (g i) z (hDg i) B hzB)
    (fun i => G.operator (p i)) forcing (fun i => jetLaplacian period (J i))
    hδ hc hβ hC hν hcoer hKt het hsymL heq hpL htL hheat
  have hop : ‖(K t).operator‖ ≤ (K t).bound :=
    coefficientOperator_norm_le (K t).coefficient (K t).measurable (K t).bound (K t).norm_bound
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hop hc.le) (familyNorm_nonneg forcing)) _)

end EulerCylinderViscousEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Removal of square-root regularization in actual finite metric-energy integral inequalities. -/

noncomputable section

namespace EulerMetricRootLimit

open MeasureTheory Set Real InnerProductSpace EulerNoncompactTransport EulerFiniteMetricEnergy
open scoped Topology

/-- A regularized square root differs from the nonnegative root by at most the regularization. -/
theorem regularized_root_le (q δ : ℝ) (hq : 0 ≤ q) (hδ : 0 ≤ δ) :
    √(q + δ ^ 2) ≤ √q + δ := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (sqrt_nonneg q) hδ, ?_⟩
  have hsq := sq_sqrt hq
  have hp := mul_nonneg (sqrt_nonneg q) hδ
  nlinarith

/-- The canonical positive regularization sequence converges at every quadratic energy value. -/
theorem regularized_root_tendsto (q : ℝ) :
    Filter.Tendsto (fun n => √(q + cutoffScale n ^ 2)) Filter.atTop (𝓝 (√q)) := by
  have hq : Filter.Tendsto (fun n => q + cutoffScale n ^ 2) Filter.atTop (𝓝 q) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), add_zero] using
      (tendsto_const_nhds.add (cutoffScale_tendsto.pow 2))
  exact (continuous_sqrt.tendsto q).comp hq

/-- At fixed finite cutoff, an integrable energy inequality survives removal of the root regularization. -/
theorem root_integral_limit (Q A F : ℝ → ℝ) (s t : ℝ) (hst : s ≤ t)
    (hQ : ContinuousOn Q (Icc s t)) (hQ0 : ∀ u ∈ Icc s t, 0 ≤ Q u)
    (hA : IntegrableOn A (Icc s t)) (hF : IntegrableOn F (Icc s t))
    (hineq : ∀ δ : ℝ, 0 < δ → √(Q t + δ ^ 2) - √(Q s + δ ^ 2) ≤
      ∫ u in s..t, (A u * √(Q u + δ ^ 2) + F u)) :
    √(Q t) - √(Q s) ≤ ∫ u in s..t, (A u * √(Q u) + F u) := by
  let μ : Measure ℝ := volume.restrict (Ioc s t)
  let fn := fun n u => A u * √(Q u + cutoffScale n ^ 2) + F u
  have hAQ : IntegrableOn (fun u => A u * √(Q u)) (Icc s t) :=
    hA.mul_continuousOn hQ.sqrt isCompact_Icc
  have hAn : Integrable A μ := hA.mono_set Ioc_subset_Icc_self
  have hFn : Integrable F μ := hF.mono_set Ioc_subset_Icc_self
  have hAQn : Integrable (fun u => A u * √(Q u)) μ := hAQ.mono_set Ioc_subset_Icc_self
  have hmeas (n : ℕ) : AEStronglyMeasurable (fn n) μ :=
    (((hA.mul_continuousOn ((hQ.add continuousOn_const).sqrt) isCompact_Icc).add hF).mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ u ∂μ,
      ‖fn n u‖ ≤ ‖A u * √(Q u)‖ + ‖A u‖ + ‖F u‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hq := hQ0 u ⟨hu.1.le, hu.2⟩
    have hr := (regularized_root_le (Q u) (cutoffScale n) hq (cutoffScale_pos n).le).trans
      (add_le_add_right (cutoffScale_le_one n) (√(Q u)))
    calc
      _ ≤ ‖A u‖ * √(Q u + cutoffScale n ^ 2) + ‖F u‖ := by
        simpa only [fn, norm_mul, Real.norm_of_nonneg (sqrt_nonneg _)] using
          norm_add_le (A u * √(Q u + cutoffScale n ^ 2)) (F u)
      _ ≤ ‖A u‖ * (√(Q u) + 1) + ‖F u‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hr (norm_nonneg (A u))) ‖F u‖
      _ = _ := by
        rw [norm_mul, Real.norm_of_nonneg (sqrt_nonneg _)]
        ring
  have hlim : ∀ᵐ u ∂μ, Filter.Tendsto (fun n => fn n u) Filter.atTop (𝓝 (A u * √(Q u) + F u)) :=
    Filter.Eventually.of_forall (fun u =>
      ((regularized_root_tendsto (Q u)).const_mul (A u)).add_const (F u))
  have hi := tendsto_integral_of_dominated_convergence
    (fun u => ‖A u * √(Q u)‖ + ‖A u‖ + ‖F u‖) hmeas
    ((hAQn.norm.add hAn.norm).add hFn.norm) hbound hlim
  have hii : Filter.Tendsto (fun n => ∫ u in s..t, fn n u) Filter.atTop
      (𝓝 (∫ u in s..t, (A u * √(Q u) + F u))) := by
    simpa only [intervalIntegral.integral_of_le hst] using hi
  exact le_of_tendsto_of_tendsto' ((regularized_root_tendsto (Q t)).sub
    (regularized_root_tendsto (Q s))) hii (fun n => hineq (cutoffScale n) (cutoffScale_pos n))

/-- The unregularized finite-family energy obeys an integral inequality even when the norm vanishes. -/
theorem family_energy_integral_bound {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : ℝ → H →L[ℝ] H) (e : ι → ℝ → H)
    (s t c ν : ℝ) (K' : ℝ → H →L[ℝ] H)
    (e' transport pressure forcing lap : ι → ℝ → H) (B C : ℝ → ℝ)
    (hst : s ≤ t) (hc : 0 < c) (hν : 0 ≤ ν)
    (hKc : ContinuousOn K (Icc s t)) (hec : ∀ i, ContinuousOn (e i) (Icc s t))
    (hB : ∀ u ∈ Ioo s t, 0 ≤ B u) (hC : ∀ u ∈ Ioo s t, 0 ≤ C u)
    (hcoercive : ∀ u ∈ Icc s t, ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪K u v, v⟫_ℝ)
    (hKd : ∀ u ∈ Ioo s t, HasDerivAt K (K' u) u)
    (hed : ∀ i u, u ∈ Ioo s t → HasDerivAt (e i) (e' i u) u)
    (hsym : ∀ u ∈ Ioo s t, ∀ v w, ⟪K u v, w⟫_ℝ = ⟪v, K u w⟫_ℝ)
    (heq : ∀ i u, u ∈ Ioo s t → e' i u + transport i u + pressure i u =
      forcing i u + ν • lap i u)
    (hp : ∀ i u, u ∈ Ioo s t → ⟪K u (e i u), pressure i u⟫_ℝ = 0)
    (ht : ∀ i u, u ∈ Ioo s t → |⟪K u (e i u), transport i u⟫_ℝ| ≤ B u * ‖e i u‖ ^ 2)
    (hheat : ∀ i u, u ∈ Ioo s t → ⟪K u (e i u), lap i u⟫_ℝ ≤ C u * ‖e i u‖ ^ 2)
    (hAint : IntegrableOn (fun u => (‖K' u‖ + 2 * B u + 2 * ν * C u) / (2 * c ^ 2)) (Icc s t))
    (hFint : IntegrableOn (fun u => (‖K u‖ / c) * familyNorm (fun i => forcing i u)) (Icc s t)) :
    familyMetricNorm (K t) (fun i => e i t) - familyMetricNorm (K s) (fun i => e i s) ≤
      ∫ u in s..t, (((‖K' u‖ + 2 * B u + 2 * ν * C u) / (2 * c ^ 2)) *
        familyMetricNorm (K u) (fun i => e i u) + (‖K u‖ / c) * familyNorm (fun i => forcing i u)) := by
  let Q := fun u => familyEnergy (K u) (fun i => e i u)
  let A := fun u => (‖K' u‖ + 2 * B u + 2 * ν * C u) / (2 * c ^ 2)
  let F := fun u => (‖K u‖ / c) * familyNorm (fun i => forcing i u)
  have hQ : ContinuousOn Q (Icc s t) :=
    continuousOn_finsetSum Finset.univ (fun i _ => (hKc.clm_apply (hec i)).inner (hec i))
  have hQ0 (u : ℝ) (hu : u ∈ Icc s t) : 0 ≤ Q u := by
    have h := familyEnergy_coercive (K u) (fun i => e i u) c (hcoercive u hu)
    exact (mul_nonneg (sq_nonneg c) (familySquaredNorm_nonneg _)).trans h
  apply root_integral_limit Q A F s t hst hQ hQ0 hAint hFint
  intro δ hδ
  have hrootc : ContinuousOn (fun u => √(Q u + δ ^ 2)) (Icc s t) :=
    (hQ.add continuousOn_const).sqrt
  have hφint : IntegrableOn (fun u => A u * √(Q u + δ ^ 2) + F u) (Icc s t) :=
    (hAint.mul_continuousOn hrootc isCompact_Icc).add hFint
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := fun u => deriv (fun v => √(Q v + δ ^ 2)) u) hst hrootc ?_ hφint ?_
  · intro u hu
    have hd := family_energy_hasDerivAt K e u ν (K' u) (fun i => e' i u)
      (fun i => transport i u) (fun i => pressure i u) (fun i => forcing i u) (fun i => lap i u)
      (hKd u hu) (fun i => hed i u hu) (hsym u hu) (fun i => heq i u hu) (fun i => hp i u hu)
    have hq := hQ0 u ⟨hu.1.le, hu.2.le⟩
    have hr := HasDerivAt.sqrt (hd.add_const (δ ^ 2)) (by nlinarith : Q u + δ ^ 2 ≠ 0)
    exact hr.differentiableAt.hasDerivAt.hasDerivWithinAt
  · intro u hu
    exact family_regularized_energy_evolution K e u δ c (B u) (C u) ν (K' u)
      (fun i => e' i u) (fun i => transport i u) (fun i => pressure i u)
      (fun i => forcing i u) (fun i => lap i u) hδ hc (hB u hu) (hC u hu) hν
      (hcoercive u ⟨hu.1.le, hu.2.le⟩) (hKd u hu) (fun i => hed i u hu) (hsym u hu)
      (fun i => heq i u hu) (fun i => hp i u hu) (fun i => ht i u hu) (fun i => hheat i u hu)

end EulerMetricRootLimit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Weighted removal of root regularization, preserving the signed derivative of the radius. -/

noncomputable section

namespace EulerWeightedRootLimit

open MeasureTheory Set Real EulerNoncompactTransport EulerMetricRootLimit
open scoped Topology

/-- Dominated convergence for the regularized scalar energy integrand on a fixed finite interval. -/
theorem regularized_integral_tendsto (Q A F : ℝ → ℝ) (s t : ℝ) (hst : s ≤ t)
    (hQ : ContinuousOn Q (Icc s t)) (hQ0 : ∀ u ∈ Icc s t, 0 ≤ Q u)
    (hA : IntegrableOn A (Icc s t)) (hF : IntegrableOn F (Icc s t)) :
    Filter.Tendsto (fun n => ∫ u in s..t, (A u * √(Q u + cutoffScale n ^ 2) + F u))
      Filter.atTop (𝓝 (∫ u in s..t, (A u * √(Q u) + F u))) := by
  let μ : Measure ℝ := volume.restrict (Ioc s t)
  let fn := fun n u => A u * √(Q u + cutoffScale n ^ 2) + F u
  have hAQ : IntegrableOn (fun u => A u * √(Q u)) (Icc s t) :=
    hA.mul_continuousOn hQ.sqrt isCompact_Icc
  have hAn : Integrable A μ := hA.mono_set Ioc_subset_Icc_self
  have hFn : Integrable F μ := hF.mono_set Ioc_subset_Icc_self
  have hAQn : Integrable (fun u => A u * √(Q u)) μ := hAQ.mono_set Ioc_subset_Icc_self
  have hmeas (n : ℕ) : AEStronglyMeasurable (fn n) μ :=
    (((hA.mul_continuousOn ((hQ.add continuousOn_const).sqrt) isCompact_Icc).add hF).mono_set Ioc_subset_Icc_self).aestronglyMeasurable
  have hbound (n : ℕ) : ∀ᵐ u ∂μ,
      ‖fn n u‖ ≤ ‖A u * √(Q u)‖ + ‖A u‖ + ‖F u‖ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hq := hQ0 u ⟨hu.1.le, hu.2⟩
    have hr := (regularized_root_le (Q u) (cutoffScale n) hq (cutoffScale_pos n).le).trans
      (add_le_add_right (cutoffScale_le_one n) (√(Q u)))
    calc
      _ ≤ ‖A u‖ * √(Q u + cutoffScale n ^ 2) + ‖F u‖ := by
        simpa only [fn, norm_mul, Real.norm_of_nonneg (sqrt_nonneg _)] using
          norm_add_le (A u * √(Q u + cutoffScale n ^ 2)) (F u)
      _ ≤ ‖A u‖ * (√(Q u) + 1) + ‖F u‖ :=
        add_le_add_left (mul_le_mul_of_nonneg_left hr (norm_nonneg (A u))) ‖F u‖
      _ = _ := by
        rw [norm_mul, Real.norm_of_nonneg (sqrt_nonneg _)]
        ring
  have hlim : ∀ᵐ u ∂μ, Filter.Tendsto (fun n => fn n u) Filter.atTop (𝓝 (A u * √(Q u) + F u)) :=
    Filter.Eventually.of_forall (fun u =>
      ((regularized_root_tendsto (Q u)).const_mul (A u)).add_const (F u))
  have hi := tendsto_integral_of_dominated_convergence
    (fun u => ‖A u * √(Q u)‖ + ‖A u‖ + ‖F u‖) hmeas
    ((hAQn.norm.add hAn.norm).add hFn.norm) hbound hlim
  have hii : Filter.Tendsto (fun n => ∫ u in s..t, fn n u) Filter.atTop
      (𝓝 (∫ u in s..t, (A u * √(Q u) + F u))) := by
    simpa only [intervalIntegral.integral_of_le hst] using hi
  exact hii

/-- Endpoint weights pass through the same genuine regularization limit. -/
theorem weighted_root_integral_limit (Q A F w : ℝ → ℝ) (s t : ℝ) (hst : s ≤ t)
    (hQ : ContinuousOn Q (Icc s t)) (hQ0 : ∀ u ∈ Icc s t, 0 ≤ Q u)
    (hA : IntegrableOn A (Icc s t)) (hF : IntegrableOn F (Icc s t))
    (hineq : ∀ δ : ℝ, 0 < δ → w t * √(Q t + δ ^ 2) - w s * √(Q s + δ ^ 2) ≤
      ∫ u in s..t, (A u * √(Q u + δ ^ 2) + F u)) :
    w t * √(Q t) - w s * √(Q s) ≤ ∫ u in s..t, (A u * √(Q u) + F u) := by
  exact le_of_tendsto_of_tendsto'
    (((regularized_root_tendsto (Q t)).const_mul (w t)).sub
      ((regularized_root_tendsto (Q s)).const_mul (w s)))
    (regularized_integral_tendsto Q A F s t hst hQ hQ0 hA hF)
    (fun n => hineq (cutoffScale n) (cutoffScale_pos n))

/-- A nonnegative differentiable weight preserves an energy differential bound with its signed derivative. -/
theorem weighted_root_integral_of_deriv_bound (Q a F w w' : ℝ → ℝ) (s t : ℝ)
    (hst : s ≤ t) (hQ : ContinuousOn Q (Icc s t)) (hQ0 : ∀ u ∈ Icc s t, 0 ≤ Q u)
    (hwc : ContinuousOn w (Icc s t)) (hw : ∀ u ∈ Ioo s t, 0 ≤ w u)
    (hwd : ∀ u ∈ Ioo s t, HasDerivAt w (w' u) u)
    (hregd : ∀ δ : ℝ, 0 < δ → ∀ u ∈ Ioo s t,
      DifferentiableAt ℝ (fun v => √(Q v + δ ^ 2)) u)
    (hreg : ∀ δ : ℝ, 0 < δ → ∀ u ∈ Ioo s t,
      deriv (fun v => √(Q v + δ ^ 2)) u ≤ a u * √(Q u + δ ^ 2) + F u)
    (hA : IntegrableOn (fun u => w u * a u + w' u) (Icc s t))
    (hF : IntegrableOn (fun u => w u * F u) (Icc s t)) :
    w t * √(Q t) - w s * √(Q s) ≤
      ∫ u in s..t, ((w u * a u + w' u) * √(Q u) + w u * F u) := by
  apply weighted_root_integral_limit Q (fun u => w u * a u + w' u) (fun u => w u * F u)
    w s t hst hQ hQ0 hA hF
  intro δ hδ
  have hrc : ContinuousOn (fun u => √(Q u + δ ^ 2)) (Icc s t) :=
    (hQ.add continuousOn_const).sqrt
  have hcont := hwc.mul hrc
  have hφint : IntegrableOn (fun u => (w u * a u + w' u) * √(Q u + δ ^ 2) + w u * F u)
      (Icc s t) := (hA.mul_continuousOn hrc isCompact_Icc).add hF
  refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le
    (g' := fun u => deriv (fun v => w v * √(Q v + δ ^ 2)) u) hst hcont ?_ hφint ?_
  · intro u hu
    exact ((hwd u hu).fun_mul (hregd δ hδ u hu).hasDerivAt).differentiableAt.hasDerivAt.hasDerivWithinAt
  · intro u hu
    rw [((hwd u hu).fun_mul (hregd δ hδ u hu).hasDerivAt).deriv]
    have h := mul_le_mul_of_nonneg_left (hreg δ hδ u hu) (hw u hu)
    nlinarith

end EulerWeightedRootLimit
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual Gevrey-weighted cylinder energy with signed radius derivative and no zero-norm differentiation. -/

noncomputable section

namespace EulerWeightedCylinderEnergy

open MeasureTheory Set Real InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerMetricTransport EulerSpatialSobolevInverse EulerCylinderSobolev EulerMetricEnergyEvolution
  EulerMetricHeatEnergy EulerFiniteMetricEnergy EulerCylinderViscousEnergy EulerWeightedRootLimit
  EulerPacketWeights EulerWeightedEnergy
open scoped ContDiff ENNReal NNReal Topology

section WeightedNorms

variable {α β H : Type*} [Fintype α] [Fintype β]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The finite external-word Gevrey sum of the source's base-word metric roots. -/
def weightedMetricSum (ρ : ℝ) (order : α → ℕ) (K : H →L[ℝ] H) (e : α → β → H) : ℝ :=
  ∑ i, weight ρ (order i) * familyMetricNorm K (e i)

/-- The same metric sum with the external derivative count, giving the radius-loss term. -/
def weightedMetricLoss (ρ : ℝ) (order : α → ℕ) (K : H →L[ℝ] H) (e : α → β → H) : ℝ :=
  ∑ i, (order i : ℝ) * weight ρ (order i) * familyMetricNorm K (e i)

/-- The actual finite weighted sum of base-word Hilbert forcing norms. -/
def weightedForcingSum (ρ : ℝ) (order : α → ℕ) (f : α → β → H) : ℝ :=
  ∑ i, weight ρ (order i) * familyNorm (f i)

end WeightedNorms

variable (period : ℝ) [Fact (0 < period)]

/-- The explicit common coefficient in the actual viscous metric-root estimate. -/
def viscousGrowthCoefficient (K : SmoothCoefficient period)
    (K' : LiftL2 period →L[ℝ] LiftL2 period) (κ : ℝ) (m : Vector3) (c ν : ℝ) (B : ℝ≥0) : ℝ :=
  (‖K'‖ + 2 * transportEnergyConstant period K κ m B +
    2 * ν * heatEnergyConstant period K c) / (2 * c ^ 2)

/-- The finite Gevrey-weighted integral energy inequality derived from the actual viscous PDE.
The signed radius term is retained exactly, and no differentiability of the unregularized norm is assumed. -/
theorem weighted_cylinder_energy_integral {α β : Type*} [Fintype α] [Fintype β]
    (order : α → ℕ) (ρ ρ' : ℝ → ℝ)
    (κ : ℝ) (m : Vector3) (K G : ℝ → SmoothCoefficient period)
    (e e' p forcing : α → β → ℝ → LiftL2 period) (z : ℝ → LiftL2 period)
    (s t c ν : ℝ) (K' : ℝ → LiftL2 period →L[ℝ] LiftL2 period) (B : ℝ → ℝ≥0)
    (J : ∀ i j u, u ∈ Ioo s t → SpatialJet period standardDirection 2 (e i j u))
    (g : α → β → ℝ → LiftDomain period → Vector3)
    (hrep : ∀ i j u, u ∈ Ioo s t → (e i j u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g i j u)
    (hg : ∀ i j u, u ∈ Ioo s t → ∀ x, ContDiff ℝ ∞ (localFieldLift period (g i j u) x))
    (hDg : ∀ i j u, u ∈ Ioo s t → MemLp (fun x => fderiv ℝ (localFieldLift period (g i j u) x) 0)
      2 (liftMeasure period))
    (hst : s ≤ t) (hc : 0 < c) (hν : 0 ≤ ν)
    (hρc : ContinuousOn ρ (Icc s t)) (hρpos : ∀ u ∈ Icc s t, 0 < ρ u)
    (hρd : ∀ u ∈ Ioo s t, HasDerivAt ρ (ρ' u) u)
    (hKc : ContinuousOn (fun u => (K u).operator) (Icc s t))
    (hec : ∀ i j, ContinuousOn (e i j) (Icc s t))
    (hKt : ∀ u ∈ Ioo s t, HasDerivAt (fun v => (K v).operator) (K' u) u)
    (het : ∀ i j u, u ∈ Ioo s t → HasDerivAt (e i j) (e' i j u) u)
    (hsym : ∀ u ∈ Ioo s t, ∀ x v w,
      ⟪(K u).coefficient x v, w⟫_ℝ = ⟪v, (K u).coefficient x w⟫_ℝ)
    (hpos : ∀ u ∈ Icc s t, ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪(K u).coefficient x v, v⟫_ℝ)
    (hKG : ∀ u ∈ Ioo s t, ∀ x v, (K u).coefficient x ((G u).coefficient x v) = v)
    (hediv : ∀ i j u, u ∈ Ioo s t → e i j u ∈ divergenceFreeSpace period κ m)
    (hp : ∀ i j u, u ∈ Ioo s t → p i j u ∈ gradientSpace period κ m)
    (hz : ∀ u ∈ Ioo s t, z u ∈ divergenceFreeSpace period κ m)
    (hzB : ∀ u ∈ Ioo s t, ∀ᵐ x ∂liftMeasure period, ‖z u x‖ ≤ B u)
    (heq : ∀ i j u (hu : u ∈ Ioo s t), e' i j u +
      EulerRepresentativeMetricEvolution.liftedTransport period κ m (g i j u) (z u)
        (hDg i j u hu) (B u) (hzB u hu) + (G u).operator (p i j u) =
      forcing i j u + ν • jetLaplacian period (J i j u hu))
    (hAint : ∀ i, IntegrableOn (fun u => weight (ρ u) (order i) *
        viscousGrowthCoefficient period (K u) (K' u) κ m c ν (B u) +
      (ρ' u / ρ u) * (order i : ℝ) * weight (ρ u) (order i)) (Icc s t))
    (hFint : ∀ i, IntegrableOn (fun u => weight (ρ u) (order i) *
      ((((K u).bound : ℝ) / c) * familyNorm (fun j => forcing i j u))) (Icc s t)) :
    weightedMetricSum (ρ t) order (K t).operator (fun i j => e i j t) -
      weightedMetricSum (ρ s) order (K s).operator (fun i j => e i j s) ≤
      ∫ u in s..t,
        viscousGrowthCoefficient period (K u) (K' u) κ m c ν (B u) *
          weightedMetricSum (ρ u) order (K u).operator (fun i j => e i j u) +
        (ρ' u / ρ u) * weightedMetricLoss (ρ u) order (K u).operator (fun i j => e i j u) +
        (((K u).bound : ℝ) / c) * weightedForcingSum (ρ u) order (fun i j => forcing i j u) := by
  let Q := fun i u => familyEnergy (K u).operator (fun j => e i j u)
  let a := fun u => viscousGrowthCoefficient period (K u) (K' u) κ m c ν (B u)
  let F := fun i u => (((K u).bound : ℝ) / c) * familyNorm (fun j => forcing i j u)
  let w := fun i u => weight (ρ u) (order i)
  let w' := fun i u => (ρ' u / ρ u) * (order i : ℝ) * weight (ρ u) (order i)
  let A := fun i u => w i u * a u + w' i u
  let Ψ := fun i u => A i u * √(Q i u) + w i u * F i u
  have hQ (i : α) : ContinuousOn (Q i) (Icc s t) :=
    continuousOn_finsetSum Finset.univ (fun j _ => (hKc.clm_apply (hec i j)).inner (hec i j))
  have hQ0 (i : α) (u : ℝ) (hu : u ∈ Icc s t) : 0 ≤ Q i u := by
    have hcoer : ∀ v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪(K u).operator v, v⟫_ℝ :=
      coefficientOperator_coercive (K u).coefficient (K u).measurable (K u).bound
        (K u).norm_bound (c ^ 2) (hpos u hu)
    exact (mul_nonneg (sq_nonneg c) (familySquaredNorm_nonneg _)).trans
      (familyEnergy_coercive (K u).operator (fun j => e i j u) c hcoer)
  have hregd (i : α) (δ : ℝ) (hδ : 0 < δ) (u : ℝ) (hu : u ∈ Ioo s t) :
      DifferentiableAt ℝ (fun v => √(Q i v + δ ^ 2)) u := by
    have hsymL : ∀ v w, ⟪(K u).operator v, w⟫_ℝ = ⟪v, (K u).operator w⟫_ℝ :=
      coefficientOperator_inner_swap (K u).coefficient (K u).measurable
        (K u).bound (K u).norm_bound (hsym u hu)
    have hd : HasDerivAt (Q i) (∑ j, (⟪K' u (e i j u), e i j u⟫_ℝ +
        2 * ⟪(K u).operator (e i j u), e' i j u⟫_ℝ)) u :=
      HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
        metric_energy_hasDerivAt (fun v => (K v).operator) (e i j) u (K' u) (e' i j u)
          (hKt u hu) (het i j u hu) hsymL)
    have hq := hQ0 i u ⟨hu.1.le, hu.2.le⟩
    exact (HasDerivAt.sqrt (hd.add_const (δ ^ 2)) (by nlinarith : Q i u + δ ^ 2 ≠ 0)).differentiableAt
  have hreg (i : α) (δ : ℝ) (hδ : 0 < δ) (u : ℝ) (hu : u ∈ Ioo s t) :
      deriv (fun v => √(Q i v + δ ^ 2)) u ≤ a u * √(Q i u + δ ^ 2) + F i u := by
    exact finite_cylinder_viscous_energy period κ m K (G u) (e i) u δ c ν (K' u)
      (fun j => e' i j u) (fun j => p i j u) (fun j => forcing i j u) (z u)
      (fun j => J i j u hu) (fun j => g i j u) (fun j => hrep i j u hu) (fun j => hg i j u hu)
      (fun j => hDg i j u hu) hδ hc hν (hKt u hu) (fun j => het i j u hu)
      (hsym u hu) (hpos u ⟨hu.1.le, hu.2.le⟩) (hKG u hu) (fun j => hediv i j u hu)
      (fun j => hp i j u hu) (hz u hu) (B u) (hzB u hu) (fun j => heq i j u hu)
  have hi (i : α) : w i t * √(Q i t) - w i s * √(Q i s) ≤ ∫ u in s..t, Ψ i u := by
    apply weighted_root_integral_of_deriv_bound (Q i) a (F i) (w i) (w' i) s t
      hst (hQ i) (hQ0 i) ?_ ?_ ?_ (hregd i) (hreg i) (hAint i) (hFint i)
    · exact (hρc.pow (order i)).div_const (((order i).factorial : ℝ) ^ 2)
    · intro u hu
      exact (weight_pos (hρpos u ⟨hu.1.le, hu.2.le⟩) (order i)).le
    · intro u hu
      exact weight_hasDerivAt ρ (ρ' u) u (hρd u hu) (hρpos u ⟨hu.1.le, hu.2.le⟩) (order i)
  have hΨ (i : α) : IntervalIntegrable (Ψ i) volume s t := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hst).mpr
    exact ((hAint i).mul_continuousOn (hQ i).sqrt isCompact_Icc).add (hFint i)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset α)) => hi i)
  rw [Finset.sum_sub_distrib] at hsum
  rw [← intervalIntegral.integral_finsetSum (fun i _ => hΨ i)] at hsum
  have halg (u : ℝ) : (∑ i, Ψ i u) =
      a u * weightedMetricSum (ρ u) order (K u).operator (fun i j => e i j u) +
      (ρ' u / ρ u) * weightedMetricLoss (ρ u) order (K u).operator (fun i j => e i j u) +
      (((K u).bound : ℝ) / c) * weightedForcingSum (ρ u) order (fun i j => forcing i j u) := by
    simp only [Ψ, A, w, w', F, Q, weightedMetricSum, weightedMetricLoss, weightedForcingSum,
      familyMetricNorm, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    simp only [mul_comm, mul_left_comm, mul_assoc]
  simpa only [halg, w, Q, a, weightedMetricSum, familyMetricNorm] using hsum

end EulerWeightedCylinderEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Cutoff-independent comparison between actual Sobolev Gevrey sums and the source's metric root energies. -/

noncomputable section

namespace EulerGevreyMetricComparison

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerJetProductBounds EulerPacketWeights
  EulerSobolevGevreyOperators EulerBaseWordMetric EulerFiniteMetricEnergy EulerWeightedCylinderEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- All external derivative words through the selected cutoff. -/
abbrev ExternalWord (N : ℕ) := Σ n : Fin (N+1), Fin n.val → Fin 4

/-- Literal base derivatives of each external word of an actual Sobolev field. -/
def energyValues {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (u : SobolevSpace period s) :
    ExternalWord N → BaseWord q → LiftL2 period := fun I =>
  baseWordValues period (EulerH6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) I.2 (by have := I.1.isLt; omega))

/-- Exact rewriting of a valid external Sobolev block as the actual base-word derivative sums. -/
theorem blockNorm_baseWords {s q n : ℕ} (u : SobolevSpace period s) (h : n+q ≤ s) :
    blockNorm period (toJet period u) q n =
      ∑ w : Fin n → Fin 4, (EulerH6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) w h).sobolevNorm := by
  rw [blockNorm_eq_word_sizes (toJet period u) h]
  apply Finset.sum_congr rfl
  intro w _
  exact sobolevSize_eq period (EulerH6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) w h)

/-- The lower comparison at one external order uses only the fixed number of base Sobolev words. -/
theorem blockNorm_metric_lower {s q n : ℕ} (u : SobolevSpace period s) (h : n+q ≤ s)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (c : ℝ) (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) :
    blockNorm period (toJet period u) q n ≤
      (Real.sqrt (Fintype.card (BaseWord q) : ℝ)/c) *
        ∑ w : Fin n → Fin 4, baseWordMetricNorm period K
          (EulerH6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) w h) := by
  rw [blockNorm_baseWords period u h, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => sobolevNorm_le_baseWordMetric period K _ c hc hK

/-- The upper metric comparison is independent of the external word count. -/
theorem blockNorm_metric_upper {s q n : ℕ} (u : SobolevSpace period s) (h : n+q ≤ s)
    (K : LiftL2 period →L[ℝ] LiftL2 period) :
    (∑ w : Fin n → Fin 4, baseWordMetricNorm period K
      (EulerH6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) w h)) ≤
      Real.sqrt ‖K‖ * blockNorm period (toJet period u) q n := by
  rw [blockNorm_baseWords period u h, Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => baseWordMetric_le_sobolevNorm period K _

/-- The metric-weighted energy is exactly the external-word sum of fixed-base metric roots. -/
theorem metricSum_eq {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) :
    weightedMetricSum ρ (fun I : ExternalWord N => I.1.val) K (energyValues period q N hN u) =
      ∑ n : Fin (N+1), weight ρ n.val * ∑ w : Fin n.val → Fin 4,
        baseWordMetricNorm period K (EulerH6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) w
          (by have := n.isLt; omega)) := by
  simp only [weightedMetricSum, Fintype.sum_sigma, Finset.mul_sum, energyValues, baseWordMetricNorm]

/-- The actual weighted Sobolev sum is controlled by metric roots with no external-cutoff constant. -/
theorem weightedNorm_metric_lower {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) (c : ℝ) (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) :
    weightedNorm period q N ρ u ≤ (Real.sqrt (Fintype.card (BaseWord q) : ℝ)/c) *
      weightedMetricSum ρ (fun I : ExternalWord N => I.1.val) K (energyValues period q N hN u) := by
  rw [metricSum_eq, weightedNorm, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h := mul_le_mul_of_nonneg_left (blockNorm_metric_lower period (q := q) (n := n.val) u (by have := n.isLt; omega) K c hc hK)
    (weight_pos hρ n.val).le
  exact h.trans_eq (by ring)

/-- The actual metric weighted energy is bounded by its Sobolev counterpart without a cutoff factor. -/
theorem weightedNorm_metric_upper {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) :
    weightedMetricSum ρ (fun I : ExternalWord N => I.1.val) K (energyValues period q N hN u) ≤
      Real.sqrt ‖K‖ * weightedNorm period q N ρ u := by
  rw [metricSum_eq, weightedNorm, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h := mul_le_mul_of_nonneg_left (blockNorm_metric_upper period (q := q) (n := n.val) u (by have := n.isLt; omega) K)
    (weight_pos hρ n.val).le
  exact h.trans_eq (by ring)

/-- At the fixed base index six the comparison uses exactly 5461 base words. -/
theorem card_baseWord_six : Fintype.card (BaseWord 6) = 5461 := by
  rw [card_baseWord]
  norm_num [Finset.sum_range_succ]

end EulerGevreyMetricComparison
end
end EulerChunkUnit

section EulerChunkUnit

/-! Fixed-base pointwise and metric-loss control by actual finite Gevrey norms. -/

noncomputable section

namespace EulerGevreyLowNorms

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerJetProductBounds EulerPacketWeights
  EulerSobolevGevreyOperators EulerBaseWordMetric EulerFiniteMetricEnergy EulerWeightedCylinderEnergy
  EulerGevreyMetricComparison EulerSobolevTransportCommutator
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Monotonicity in the fixed base Sobolev index. -/
theorem weightedNorm_mono {s p q : ℕ} (hpq : p ≤ q) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (u : SobolevSpace period s) : weightedNorm period p N ρ u ≤ weightedNorm period q N ρ u := by
  apply Finset.sum_le_sum
  intro n _
  apply mul_le_mul_of_nonneg_left _ (weight_pos hρ n).le
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : p+1 ≤ q+1))
    (fun r _ _ => (levelNorm_nonneg (toJet period u) : 0 ≤ levelNorm period (toJet period u) (n+r)))

/-- The actual base Sobolev norm is contained in every nonempty truncated weighted sum. -/
theorem restrict_norm_le_weighted {s q : ℕ} (N : ℕ) (hq : q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (u : SobolevSpace period s) : ‖restrictOperator period hq u‖ ≤ weightedNorm period q N ρ u := by
  have hbase : ‖restrictOperator period hq u‖ ≤ blockNorm period (toJet period u) q 0 := by
    rw [blockNorm_zero_eq_size (toJet period u) hq]
    have heq : sobolevSize period (directions := standardDirection) q (value period u) =
        sumNorm period (restrictOperator period hq u) := by
      rw [sumNorm_eq_jet, ← sobolevSize_eq period (toJet period (restrictOperator period hq u)), value_restrictOperator]
    rw [heq]
    exact norm_le_sumNorm period _
  have hsum := Finset.single_le_sum (s := Finset.range (N+1))
    (fun n _ => mul_nonneg (weight_pos hρ n).le (show 0 ≤ blockNorm period (toJet period u) q n from blockNorm_nonneg _))
    (show 0 ∈ Finset.range (N+1) by simp)
  have hsum' : blockNorm period (toJet period u) q 0 ≤ weightedNorm period q N ρ u := by
    simpa [weight, weightedNorm] using hsum
  exact hbase.trans hsum'

/-- The actual pointwise bound has a constant depending only on the fixed base order six, never on the external cutoff. -/
theorem value_ae_weighted {s : ℕ} (N : ℕ) (hs : 6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (u : SobolevSpace period s) :
    ∀ᵐ x ∂liftMeasure period, ‖value period u x‖ ≤ sobolevEmbeddingConstant period 6 * weightedNorm period 6 N ρ u := by
  have h := value_ae_bound period (by norm_num : 3 ≤ 6) (restrictOperator period hs u)
  filter_upwards [h] with x hx
  rw [value_restrictOperator] at hx
  exact hx.trans (mul_le_mul_of_nonneg_left (restrict_norm_le_weighted period N hs ρ hρ u)
    (sobolevEmbeddingConstant_nonneg period 6))

/-- The exact metric radius-loss sum in fixed-base word notation. -/
theorem metricLoss_eq {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) :
    weightedMetricLoss ρ (fun I : ExternalWord N => I.1.val) K (energyValues period q N hN u) =
      ∑ n : Fin (N+1), (n.val : ℝ)*weight ρ n.val * ∑ w : Fin n.val → Fin 4,
        baseWordMetricNorm period K (EulerH6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) w
          (by have := n.isLt; omega)) := by
  simp only [weightedMetricLoss, Fintype.sum_sigma, Finset.mul_sum, energyValues, baseWordMetricNorm]

/-- The actual derivative-loss Sobolev sum is controlled by metric roots with only the fixed base-order constant. -/
theorem weightedLoss_metric_lower {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (K : LiftL2 period →L[ℝ] LiftL2 period) (u : SobolevSpace period s) (c : ℝ) (hc : 0 < c)
    (hK : ∀ v, c^2*‖v‖^2 ≤ ⟪K v,v⟫_ℝ) :
    weightedLoss period q N ρ u ≤ (Real.sqrt (Fintype.card (BaseWord q) : ℝ)/c) *
      weightedMetricLoss ρ (fun I : ExternalWord N => I.1.val) K (energyValues period q N hN u) := by
  rw [metricLoss_eq, weightedLoss, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n _
  have h := mul_le_mul_of_nonneg_left
    (blockNorm_metric_lower period (q := q) (n := n.val) u (by have := n.isLt; omega) K c hc hK)
    (mul_nonneg (Nat.cast_nonneg n.val) (weight_pos hρ n.val).le)
  exact h.trans_eq (by ring)

end EulerGevreyLowNorms
end
end EulerChunkUnit

section EulerChunkUnit

/-! Summation of the actual base transport commutators with no external-cutoff constant. -/

noncomputable section

namespace EulerGevreyBaseTransport

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerH6Pressure EulerPacketWeights EulerSobolevGevreyOperators EulerBaseWordMetric EulerFiniteMetricEnergy
  EulerWeightedCylinderEnergy EulerGevreyMetricComparison EulerSobolevWordLevel EulerSobolevBaseCommutator
  EulerBaseTransportL2 EulerGevreyLowNorms

variable (period : ℝ) [Fact (0 < period)]

/-- Restriction commutes with taking an actual derivative word at a lower Sobolev level. -/
theorem restrict_wordAtLevel {s p q n : ℕ} (hq : q ≤ p) (w : Fin n → Fin 4) (hp : n+p ≤ s)
    (u : SobolevSpace period s) :
    restrictOperator period hq (wordAtLevel period p n w hp u) = wordAtLevel period q n w (by omega) u := by
  apply value_injective period
  rw [value_restrictOperator, wordAtLevel_value, wordAtLevel_value]

/-- The exact base derivative sum is contained in every truncated actual Gevrey norm. -/
theorem sumNorm_restrict_le_weighted {s q : ℕ} (hq : q ≤ s) (N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (u : SobolevSpace period s) :
    sumNorm period (restrictOperator period hq u) ≤ weightedNorm period q N ρ u := by
  have he : sumNorm period (restrictOperator period hq u) = blockNorm period (toJet period u) q 0 := by
    rw [blockNorm_zero_eq_size (toJet period u) hq]
    rw [sumNorm_eq_jet, ← sobolevSize_eq period (toJet period (restrictOperator period hq u)), value_restrictOperator]
  rw [he]
  have hsum := Finset.single_le_sum (s := Finset.range (N+1))
    (fun n _ => mul_nonneg (weight_pos hρ n).le (show 0 ≤ blockNorm period (toJet period u) q n from blockNorm_nonneg _))
    (show 0 ∈ Finset.range (N+1) by simp)
  simpa [weight, weightedNorm] using hsum

/-- Exact external-word expansion of the actual Gevrey Sobolev sum. -/
theorem weighted_word_sums {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (ρ : ℝ) (u : SobolevSpace period s) :
    (∑ I : ExternalWord N, weight ρ I.1.val * sumNorm period
      (wordAtLevel period q I.1.val I.2 (by have := I.1.isLt; omega) u)) = weightedNorm period q N ρ u := by
  rw [Fintype.sum_sigma, weightedNorm, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  rw [blockNorm_baseWords period u (by have := n.isLt; omega : n.val+q ≤ s), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [sumNorm_wordAtLevel]

/-- The literal base transport forcing at every external and base derivative word. -/
def baseTransportForcing {s : ℕ} (N : ℕ) (hN : N+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) : ExternalWord N → BaseWord 6 → LiftL2 period := fun I a =>
  baseCommutator period a.1.val (by have := a.1.isLt; omega) a.2 L hL
    (restrictOperator period (by omega : 7 ≤ s+1) u)
    (wordAtLevel period 7 I.1.val I.2 (by have := I.1.isLt; omega : I.1.val+7 ≤ s+1) v)

/-- Each base-word forcing family is controlled by the fixed H⁶ norms, with the fixed word-count factor 5461. -/
theorem baseTransportForcing_family_bound {s : ℕ} (N : ℕ) (hN : N+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (I : ExternalWord N) :
    familyNorm (baseTransportForcing period N hN L hL u v I) ≤
      (5461*baseTransportConstant period) * sumNorm period (restrictOperator period (by omega : 6 ≤ s+1) u) *
        sumNorm period (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega : I.1.val+6 ≤ s+1) v) := by
  have hb (a : BaseWord 6) : ‖baseTransportForcing period N hN L hL u v I a‖ ≤
      baseTransportConstant period * sumNorm period (restrictOperator period (by omega : 6 ≤ s+1) u) *
        sumNorm period (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega : I.1.val+6 ≤ s+1) v) := by
    have h := baseCommutator_bound period a.1.val (by have := a.1.isLt; omega) a.2 L hL
      (restrictOperator period (by omega : 7 ≤ s+1) u)
      (wordAtLevel period 7 I.1.val I.2 (by have := I.1.isLt; omega : I.1.val+7 ≤ s+1) v)
    rw [restrictOperator_comp, restrict_wordAtLevel] at h
    exact h
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (BaseWord 6))) (fun a _ => hb a)
  exact (familyNorm_le_sum_norm _).trans (hsum.trans_eq (by
    simp only [Finset.sum_const, Finset.card_univ, card_baseWord_six, nsmul_eq_mul]; ring))

/-- The actual weighted base transport forcing has no external derivative loss or cutoff-dependent coefficient. -/
theorem baseTransportForcing_weighted_bound {s : ℕ} (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val) (baseTransportForcing period N hN L hL u v) ≤
      (5461*baseTransportConstant period)*weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (ExternalWord N))) (fun I _ =>
    mul_le_mul_of_nonneg_left (baseTransportForcing_family_bound period N hN L hL u v I) (weight_pos hρ I.1.val).le)
  have he : (∑ I : ExternalWord N, weight ρ I.1.val *
      ((5461*baseTransportConstant period)*sumNorm period (restrictOperator period (by omega : 6 ≤ s+1) u)*
        sumNorm period (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) v))) =
      (5461*baseTransportConstant period)*sumNorm period (restrictOperator period (by omega : 6 ≤ s+1) u)*weightedNorm period 6 N ρ v := by
    rw [← weighted_word_sums period 6 N (by omega : N+6 ≤ s+1) ρ v, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun I _ => by ring)
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sumNorm_restrict_le_weighted period (by omega : 6 ≤ s+1) N ρ hρ u)
    (mul_nonneg (by norm_num) (baseTransportConstant_nonneg period))) (weightedNorm_nonneg period 6 N ρ hρ v))

end EulerGevreyBaseTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! The lower Sobolev pressure estimate needed for the base energy commutator. -/

noncomputable section

namespace EulerH6Nonlinear

open MeasureTheory InnerProductSpace EulerSobolev EulerCylinderSobolev EulerCylinderAlgebra
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives EulerVectorCylinder
  EulerJetProductBounds EulerSpatialSobolevInverse EulerPacketWeights EulerH6Pressure
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine pressure of transport has an unshifted H⁵ bound using only H⁶ velocity at the same external cutoff. -/
theorem nonlinear_pressure_lower_bound {s : ℕ} {A : SmoothCoefficient period} {F : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection s F)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪A.coefficient x v, v⟫_ℝ)
    (N : ℕ) (hN : N + 5 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 5 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4 * M * (ρ * Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 5 l ≤ Rc ^ l * (l.factorial : ℝ) ^ 2)
    (b : LiftDomain period → Domain 4) (e : LiftDomain period → Vector3)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (he : ∀ x, ContDiff ℝ ∞ (localFieldLift period e x))
    (hbL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period))
    (heL2 : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w e) 2 (liftMeasure period))
    (hsource : (F : LiftDomain period → Vector3) =ᵐ[liftMeasure period] transportField period 3 b e) :
    (∑ n ∈ Finset.range (N+1), weight ρ n *
      blockNorm period (J.solvePressure K κ m c hc hpos) 5 n) ≤
      2 * M * (5460 * lowerProductConstant period 3) *
        (∑ l ∈ Finset.range (N+1), weight ρ l * wordSobolevNorm period 6 l b) *
        (∑ j ∈ Finset.range (N+1), weight ρ j * wordSobolevNorm period 6 j e) := by
  have hFs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (transportField period 3 b e) x) := by
    apply smooth_sum period Finset.univ
    intro i _ x
    exact (postcomp_smooth period (coordinate 4 i) b hb x).smul (fieldDerivative_smooth period _ e he x)
  have heq : (∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period J 5 n) =
      ∑ n ∈ Finset.range (N+1), weight ρ n *
        wordSobolevNorm period 5 n (transportField period 3 b e) := by
    apply Finset.sum_congr rfl
    intro n hn
    rw [blockNorm_eq_classical period J (by have := Finset.mem_range.mp hn; omega) _ hsource hFs]
  have hp := pressure_unshifted_Hq_bound period K J κ m c hc hpos N hN (by omega)
    ρ Rc M hρ hRc hM hbase hsmall hcoeff
  rw [heq] at hp
  have ht := mul_le_mul_of_nonneg_left
    (transport_lower_weighted_bound period N ρ hρ b e hb he hbL2 heL2)
    (show 0 ≤ 2*M by linarith)
  exact hp.trans (ht.trans_eq (by ring))


end EulerH6Nonlinear
end
end EulerChunkUnit

section EulerChunkUnit

/-! Cutoff-independent nonlinear pressure bounds for actual finite-Sobolev transport sources. -/

noncomputable section

namespace EulerGevreyPressureTransport

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMetricTransport EulerH6Pressure EulerPacketWeights
  EulerSobolevGevreyOperators EulerSobolevTransport EulerSobolevL2Product EulerFunctionalVelocity
  EulerH6Nonlinear EulerVectorCylinder EulerSobolevTransportCommutator EulerSobolevCoefficientPressure
  EulerSobolevGevreyProduct EulerSobolevHeat
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

local instance pressureTransportGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance pressureTransportSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Actual coefficient pressure blocks agree with the genuine pressure-jet construction. -/
theorem pressure_block_eq {s q n : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (u : SobolevSpace period s) (h : n+q ≤ s) :
    blockNorm period (toJet period (pressureSobolevOperator period K κ m c hc hpos u)) q n =
      blockNorm period ((toJet period u).solvePressure K κ m c hc hpos) q n :=
  blockNorm_unique period _ _ (pressureSobolevOperator_value period K κ m c hc hpos u) h h

/-- The actual finite-Sobolev pressure generated by the nonlinear transport source. -/
def transportPressure {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) : SobolevSpace period s :=
  pressureSobolevOperator period K κ m c hc hpos (transportBilinear period hs L hL u v)

/-- The nonlinear pressure depends continuously on its actual Sobolev velocity inputs. -/
theorem transportPressure_continuous {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    Continuous (fun p : SobolevSpace period (s+1) × SobolevSpace period (s+1) =>
      transportPressure period hs K κ m c hc hpos L hL p.1 p.2) :=
  (pressureSobolevOperator period K κ m c hc hpos).continuous.comp (transportBilinear period hs L hL).continuous₂

/-- The four-component lifted velocity bound in a finite weighted norm. -/
theorem velocityMap_weighted_bound (q N : ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (f : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    (∑ n ∈ Finset.range (N+1), weight ρ n*wordSobolevNorm period q n (velocityMap L ∘ f)) ≤
      4 * ∑ n ∈ Finset.range (N+1), weight ρ n*wordSobolevNorm period q n f := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ =>
    (mul_le_mul_of_nonneg_left (velocityMap_word_bound period q n L hL f hf hfL) (weight_pos hρ n).le).trans_eq (by ring)

/-- The actual unshifted H⁵ nonlinear pressure estimate on smooth Sobolev representatives. -/
theorem transportPressure_lower_smooth {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+5 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 5 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 5 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    weightedNorm period 5 N ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (8*M*(5460*lowerProductConstant period 3))*weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v := by
  let b := velocityMap L ∘ f
  have hb := postcomp_smooth period (velocityMap L) f hf
  have hbL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (le_refl j) (velocityMap L) f hf (fun r _ a => hfL r a) w
  have hp := nonlinear_pressure_lower_bound period K (toJet period (transportBilinear period hs L hL u v))
    κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff b g hb hg hbL hgL
    (transport_ae_velocityMap period hs L hL u v f g hu hv hg)
  have heq : weightedNorm period 5 N ρ (transportPressure period hs K κ m c hc hpos L hL u v) =
      ∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period
        ((toJet period (transportBilinear period hs L hL u v)).solvePressure K κ m c hc hpos) 5 n := by
    apply Finset.sum_congr rfl
    intro n hn
    exact congrArg (fun a : ℝ => weight ρ n*a)
      (pressure_block_eq period (q := 5) (n := n) K κ m c hc hpos (transportBilinear period hs L hL u v)
        (by have := Finset.mem_range.mp hn; omega : n+5 ≤ s))
  rw [heq]
  conv_rhs => rw [weightedNorm_eq_classical period 6 N (by omega) ρ u f hu hf,
    weightedNorm_eq_classical period 6 N (by omega) ρ v g hv hg]
  have hcoef : 0 ≤ 2*M*(5460*lowerProductConstant period 3) := by
    exact mul_nonneg (by linarith) (mul_nonneg (by norm_num) (lowerProductConstant_nonneg period 3))
  have hv0 : 0 ≤ ∑ j ∈ Finset.range (N+1), weight ρ j * wordSobolevNorm period 6 j g :=
    Finset.sum_nonneg fun j _ => mul_nonneg (weight_pos hρ j).le (wordSobolevNorm_nonneg period 6 j g)
  exact hp.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (velocityMap_weighted_bound period 6 N ρ hρ L hL f hf hfL) hcoef) hv0).trans_eq (by ring))

/-- The lower-order nonlinear pressure estimate holds for the actual finite-Sobolev fields used by the solver. -/
theorem transportPressure_lower {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+5 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 5 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 5 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    weightedNorm period 5 N ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (8*M*(5460*lowerProductConstant period 3))*weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v := by
  let U : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n u)
  let V : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n v)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto V Filter.atTop (𝓝 v) := smoothApprox_tendsto period v
  have hpairs : Filter.Tendsto (fun n => (U n,V n)) Filter.atTop (𝓝 (u,v)) := hU.prodMk_nhds hV
  have hP : Filter.Tendsto
      (fun p : SobolevSpace period (s+1) × SobolevSpace period (s+1) => transportPressure period hs K κ m c hc hpos L hL p.1 p.2)
      (𝓝 (u,v)) (𝓝 (transportPressure period hs K κ m c hc hpos L hL u v)) :=
    (transportPressure_continuous period hs K κ m c hc hpos L hL).tendsto (u,v)
  have hpress := hP.comp hpairs
  have hW5 : Continuous (weightedNorm period (s := s) 5 N ρ) := continuous_weighted_blockNorm period N hN ρ
  have hleft := (hW5.tendsto _).comp hpress
  have hW : Continuous (weightedNorm period (s := s+1) 6 N ρ) := continuous_weighted_blockNorm period N (by omega) ρ
  have hright : Filter.Tendsto (fun n => (8*M*(5460*lowerProductConstant period 3))*weightedNorm period 6 N ρ (U n)*weightedNorm period 6 N ρ (V n))
      Filter.atTop (𝓝 ((8*M*(5460*lowerProductConstant period 3))*weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v)) :=
    ((hW.tendsto u |>.comp hU).const_mul (8*M*(5460*lowerProductConstant period 3))).mul (hW.tendsto v |>.comp hV)
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  exact transportPressure_lower_smooth period hs K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff
    L hL (U n) (V n) f g hf hg hfs hgs hfL hgL

end EulerGevreyPressureTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Cutoff-independent nonlinear pressure bounds for actual finite-Sobolev transport sources. -/

noncomputable section

namespace EulerGevreyPressureTransport

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMetricTransport EulerH6Pressure EulerPacketWeights
  EulerSobolevGevreyOperators EulerSobolevTransport EulerSobolevL2Product EulerFunctionalVelocity
  EulerH6Nonlinear EulerVectorCylinder EulerSobolevTransportCommutator EulerSobolevCoefficientPressure
  EulerSobolevGevreyProduct EulerSobolevHeat
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

local instance shiftedTransportGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance shiftedTransportSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The shifted actual H⁶ pressure sum stops one derivative below the velocity cutoff. -/
def shiftedPressureNorm {s : ℕ} (N : ℕ) (ρ : ℝ) (p : SobolevSpace period s) : ℝ :=
  ∑ n ∈ Finset.range (N+1), ((n+1 : ℕ) : ℝ)*weight ρ (n+1)*blockNorm period (toJet period p) 6 n

/-- Continuity on the genuine Sobolev domain of the shifted pressure norm. -/
theorem continuous_shiftedPressureNorm {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) :
    Continuous (shiftedPressureNorm period (s := s) N ρ) := by
  apply continuous_finsetSum
  intro n hn
  exact (continuous_blockNorm period (by have := Finset.mem_range.mp hn; omega : n+6 ≤ s)).const_mul _

/-- The actual shifted H⁶ nonlinear pressure estimate on smooth Sobolev representatives. -/
theorem transportPressure_shifted_smooth {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hv : (value period v : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    shiftedPressureNorm period N ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (16*M*productConstant period 3)*weightedNorm period 6 (N+1) ρ u*weightedLoss period 6 (N+1) ρ v := by
  let b := velocityMap L ∘ f
  have hb := postcomp_smooth period (velocityMap L) f hf
  have hbL : ∀ j, ∀ w : Fin j → Fin 4, MemLp (iteratedFieldDerivative period w b) 2 (liftMeasure period) :=
    fun j w => postcomp_word_memLp period (le_refl j) (velocityMap L) f hf (fun r _ a => hfL r a) w
  have hp := nonlinear_pressure_shifted_bound period K (toJet period (transportBilinear period hs L hL u v))
    κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff b g hb hg hbL hgL
    (transport_ae_velocityMap period hs L hL u v f g hu hv hg)
  have heq : shiftedPressureNorm period N ρ (transportPressure period hs K κ m c hc hpos L hL u v) =
      ∑ n ∈ Finset.range (N+1), ((n+1 : ℕ) : ℝ) * weight ρ (n+1) * blockNorm period
        ((toJet period (transportBilinear period hs L hL u v)).solvePressure K κ m c hc hpos) 6 n := by
    apply Finset.sum_congr rfl
    intro n hn
    exact congrArg (fun a : ℝ => ((n+1 : ℕ) : ℝ)*weight ρ (n+1)*a)
      (pressure_block_eq period (q := 6) (n := n) K κ m c hc hpos (transportBilinear period hs L hL u v)
        (by have := Finset.mem_range.mp hn; omega : n+6 ≤ s))
  rw [heq]
  conv_rhs => rw [weightedNorm_eq_classical period 6 (N+1) (by omega) ρ u f hu hf,
    weightedLoss_eq_classical period 6 (N+1) (by omega) ρ v g hv hg]
  have hcoef : 0 ≤ 4*M*productConstant period 3 := mul_nonneg (by linarith) (productConstant_nonneg period 3)
  have hv0 : 0 ≤ ∑ j ∈ Finset.range (N+2), (j : ℝ)*weight ρ j * wordSobolevNorm period 6 j g :=
    Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg j) (weight_pos hρ j).le) (wordSobolevNorm_nonneg period 6 j g)
  exact hp.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (velocityMap_weighted_bound period 6 (N+1) ρ hρ L hL f hf hfL) hcoef) hv0).trans_eq (by ring))

/-- The shifted nonlinear pressure estimate holds for the actual finite-Sobolev fields used by the solver. -/
theorem transportPressure_shifted {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    shiftedPressureNorm period N ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (16*M*productConstant period 3)*weightedNorm period 6 (N+1) ρ u*weightedLoss period 6 (N+1) ρ v := by
  let U : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n u)
  let V : ℕ → SobolevSpace period (s+1) := fun n => restrictOperator period (by omega : s+1 ≤ s+1+3) (smoothApprox period (s+1) n v)
  have hU : Filter.Tendsto U Filter.atTop (𝓝 u) := smoothApprox_tendsto period u
  have hV : Filter.Tendsto V Filter.atTop (𝓝 v) := smoothApprox_tendsto period v
  have hpairs : Filter.Tendsto (fun n => (U n,V n)) Filter.atTop (𝓝 (u,v)) := hU.prodMk_nhds hV
  have hP : Filter.Tendsto
      (fun p : SobolevSpace period (s+1) × SobolevSpace period (s+1) => transportPressure period hs K κ m c hc hpos L hL p.1 p.2)
      (𝓝 (u,v)) (𝓝 (transportPressure period hs K κ m c hc hpos L hL u v)) :=
    (transportPressure_continuous period hs K κ m c hc hpos L hL).tendsto (u,v)
  have hpress := hP.comp hpairs
  have hW5 : Continuous (shiftedPressureNorm period (s := s) N ρ) := continuous_shiftedPressureNorm period N hN ρ
  have hleft := (hW5.tendsto _).comp hpress
  have hW : Continuous (weightedNorm period (s := s+1) 6 (N+1) ρ) := continuous_weighted_blockNorm period (N+1) (by omega) ρ
  have hY : Continuous (weightedLoss period (s := s+1) 6 (N+1) ρ) := continuous_weightedLoss period 6 (N+1) (by omega) ρ
  have hright : Filter.Tendsto (fun n => (16*M*productConstant period 3)*weightedNorm period 6 (N+1) ρ (U n)*weightedLoss period 6 (N+1) ρ (V n))
      Filter.atTop (𝓝 ((16*M*productConstant period 3)*weightedNorm period 6 (N+1) ρ u*weightedLoss period 6 (N+1) ρ v)) :=
    ((hW.tendsto u |>.comp hU).const_mul (16*M*productConstant period 3)).mul (hY.tendsto v |>.comp hV)
  apply le_of_tendsto_of_tendsto hleft hright
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨f,hf,hfs,hfL⟩ := smoothApprox_representative_all period n u
  obtain ⟨g,hg,hgs,hgL⟩ := smoothApprox_representative_all period n v
  exact transportPressure_shifted_smooth period hs K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff
    L hL (U n) (V n) f g hf hg hfs hgs hfL hgL


end EulerGevreyPressureTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual base-order pressure commutator needs only one fewer pressure derivative. -/

noncomputable section

namespace EulerBasePressureCommutator

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerH6Pressure EulerJetProductBounds EulerPacketWeights
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Sum of the strictly positive coefficient derivative bounds at the fixed base index six. -/
def baseCoefficientSum {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A) : ℝ :=
  ∑ l ∈ Finset.range 6, boundLevel period K (l+1)

omit [Fact (0 < period)] in
theorem baseCoefficientSum_nonneg {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A) : 0 ≤ baseCoefficientSum period K :=
  Finset.sum_nonneg fun _ _ => boundLevel_nonneg K

/-- Every pressure derivative of order at most five is controlled by its genuine H⁵ norm. -/
theorem pressure_level_le_five {p : LiftL2 period}
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection 6 p) {j : ℕ} (hj : j ≤ 5) :
    levelNorm period J j ≤ sobolevSize period (directions := standardDirection) 5 p := by
  rw [← blockNorm_zero_eq_size J (by norm_num : 5 ≤ 6)]
  change levelNorm period J j ≤ ∑ r ∈ Finset.range 6, levelNorm period J r
  have hmem : j ∈ Finset.range 6 := Finset.mem_range.mpr (by omega)
  exact Finset.single_le_sum (fun r _ => (levelNorm_nonneg J : 0 ≤ levelNorm period J r)) hmem

/-- At each base derivative order, the actual coefficient commutator uses only H⁵ pressure. -/
theorem base_order_bound {A : SmoothCoefficient period} {p : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection 6 p) (r : ℕ) (hr : r ≤ 6) :
    commutatorBlock K J 0 r ≤ 64 * baseCoefficientSum period K * sobolevSize period (directions := standardDirection) 5 p := by
  apply (commutatorBlock_bound K J (by omega : r+0 ≤ 6)).trans
  rw [commutatorConvolution_eq_sum]
  have hs : (∑ l ∈ Finset.range r, (r.choose (l+1) : ℝ)*coefficientBlock period K 0 (l+1)*blockNorm period J 0 (r-(l+1))) ≤
      64 * (∑ l ∈ Finset.range r, boundLevel period K (l+1)) * sobolevSize period (directions := standardDirection) 5 p := by
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro l hl
    have hj : r-(l+1) ≤ 5 := by have := Finset.mem_range.mp hl; omega
    have hc : (r.choose (l+1) : ℝ) ≤ 64 := by
      have h1 : (r.choose (l+1) : ℝ) ≤ (2 : ℝ)^r := by exact_mod_cast Nat.choose_le_two_pow r (l+1)
      exact h1.trans ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr).trans_eq (by norm_num))
    simpa [coefficientBlock, blockNorm] using
      (mul_le_mul (mul_le_mul_of_nonneg_right hc (boundLevel_nonneg K))
        (pressure_level_le_five period J hj) (levelNorm_nonneg J)
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 64) (boundLevel_nonneg K)))

  apply hs.trans
  apply mul_le_mul_of_nonneg_right _ (sobolevSize_nonneg 5 p)
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 64)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hr) (fun _ _ _ => boundLevel_nonneg K)

/-- Summing all base orders through six leaves a fixed constant and only H⁵ pressure. -/
theorem base_sum_bound {A : SmoothCoefficient period} {p : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection 6 p) :
    (∑ r ∈ Finset.range 7, commutatorBlock K J 0 r) ≤
      448 * baseCoefficientSum period K * sobolevSize period (directions := standardDirection) 5 p := by
  have h := Finset.sum_le_sum (s := Finset.range 7) (fun r hr => base_order_bound period K J r (by have := Finset.mem_range.mp hr; omega))
  exact h.trans_eq (by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring)

/-- The actual base pressure commutators after an external derivative word. -/
def basePressureBlock {s : ℕ} {A : SmoothCoefficient period} {p : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection s p) (n : ℕ) (hn : n+6 ≤ s) : ℝ :=
  ∑ w : Fin n → Fin 4, ∑ r ∈ Finset.range 7,
    commutatorBlock K (EulerH6Pressure.SpatialJet.derivativeJet (q := 6) J w hn) 0 r

/-- At every external order, the base commutator loses no external derivative. -/
theorem basePressureBlock_bound {s : ℕ} {A : SmoothCoefficient period} {p : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection s p) (n : ℕ) (hn : n+6 ≤ s) :
    basePressureBlock period K J n hn ≤ 448 * baseCoefficientSum period K * blockNorm period J 5 n := by
  rw [blockNorm_eq_word_sizes J (by omega : n+5 ≤ s), Finset.mul_sum]
  exact Finset.sum_le_sum fun w _ => base_sum_bound period K (EulerH6Pressure.SpatialJet.derivativeJet J w hn)

/-- The complete finite weighted base pressure commutator is controlled by the unshifted H⁵ pressure sum. -/
theorem basePressure_weighted_bound {s : ℕ} {A : SmoothCoefficient period} {p : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (J : EulerSpatialSobolevInverse.SpatialJet period standardDirection s p) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) :
    (∑ n : Fin (N+1), weight ρ n.val * basePressureBlock period K J n.val (by have := n.isLt; omega)) ≤
      448 * baseCoefficientSum period K * ∑ n ∈ Finset.range (N+1), weight ρ n * blockNorm period J 5 n := by
  rw [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  exact Finset.sum_le_sum fun n _ =>
    (mul_le_mul_of_nonneg_left (basePressureBlock_bound period K J n.val (by have := n.isLt; omega))
      (weight_pos hρ n.val).le).trans_eq (by ring)

end EulerBasePressureCommutator
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual external pressure commutators controlled by the shifted pressure sum below the velocity cutoff. -/

noncomputable section

namespace EulerPressureCommutatorWeights

open Finset EulerPacketWeights EulerWeightedConvolution EulerWeightedPressure EulerGevrey
  EulerJetProductBounds

/-- Remove the coefficient's zeroth order, which is absent from every commutator. -/
def positivePart (A : ℕ → ℝ) (n : ℕ) : ℝ := if n = 0 then 0 else A n

/-- Delay a pressure sequence by one order so the external radius-loss convolution has the source's exact index. -/
def delayed (P : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => P n

/-- The positive coefficient sum is a geometric tail, uniformly in its cutoff. -/
theorem positiveCoefficientSum_bound (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hsmall : ρ*Rc ≤ 1/2) (N : ℕ) (A : ℕ → ℝ)
    (hA : ∀ l, 1 ≤ l → l ≤ N → A l ≤ Rc^l * (l.factorial : ℝ)^2) :
    (∑ l ∈ range (N+1), weight ρ l * positivePart A l) ≤ 2*(ρ*Rc) := by
  rw [sum_range_succ']
  simp only [positivePart, Nat.add_one_ne_zero, ite_false, ite_true, mul_zero, add_zero]
  calc
    _ ≤ ∑ l ∈ range N, (ρ*Rc)^(l+1) := by
      apply sum_le_sum
      intro l hl
      have h := mul_le_mul_of_nonneg_left (hA (l+1) (by omega) (by have := mem_range.mp hl; omega)) (weight_pos hρ (l+1)).le
      have he : weight ρ (l+1) * (Rc^(l+1)*((l+1).factorial : ℝ)^2) = (ρ*Rc)^(l+1) := by
        unfold weight
        rw [mul_pow]
        field_simp [factorial_cast_ne_zero]
      exact h.trans_eq he
    _ ≤ _ := geometric_tail_le_two_mul (ρ*Rc) (mul_nonneg hρ.le hRc) hsmall N

/-- The delayed pressure sum is exactly the shifted sum strictly below the cutoff. -/
theorem delayed_weighted_sum (ρ : ℝ) (N : ℕ) (P : ℕ → ℝ) :
    (∑ j ∈ range (N+1), (j : ℝ)*weight ρ j*delayed P j) =
      ∑ j ∈ range N, ((j+1 : ℕ) : ℝ)*weight ρ (j+1)*P j := by
  rw [sum_range_succ']
  simp only [delayed, Nat.cast_zero, zero_mul, add_zero]

/-- The external commutator is controlled by the shifted lower-order pressure sum, without pressure order N. -/
theorem commutator_weighted_shifted (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hsmall : ρ*Rc ≤ 1/2) (N : ℕ) (A P : ℕ → ℝ)
    (hA0 : ∀ l, 0 ≤ A l) (hP : ∀ l, 0 ≤ P l)
    (hA : ∀ l, 1 ≤ l → l ≤ N → A l ≤ Rc^l * (l.factorial : ℝ)^2) :
    (∑ n ∈ range (N+1), weight ρ n * commutatorConvolution A P n) ≤
      2*Rc * ∑ j ∈ range N, ((j+1 : ℕ) : ℝ)*weight ρ (j+1)*P j := by
  have ha : ∀ l, 0 ≤ positivePart A l := fun l => by unfold positivePart; split <;> first | exact le_rfl | exact hA0 l
  have hp : ∀ l, 0 ≤ delayed P l := by intro l; cases l with | zero => exact le_rfl | succ l => exact hP l
  have he : (∑ n ∈ range (N+1), weight ρ n * commutatorConvolution A P n) =
      ∑ n ∈ range (N+1), ∑ l ∈ range n,
        weight ρ n * (n.choose (l+1) : ℝ) * positivePart A (l+1) * delayed P (n-l) := by
    simp only [commutatorConvolution_eq_sum, mul_sum]
    apply sum_congr rfl
    intro n _
    apply sum_congr rfl
    intro l hl
    have hn : n-l = (n-(l+1))+1 := by have := mem_range.mp hl; omega
    rw [hn]
    simp only [positivePart, Nat.add_one_ne_zero, ite_false, delayed]
    ring
  rw [he]
  have h := external_commutator_sum ρ hρ N (positivePart A) (delayed P) ha hp
  rw [delayed_weighted_sum] at h
  have hs : 0 ≤ ∑ j ∈ range N, ((j+1 : ℕ) : ℝ)*weight ρ (j+1)*P j :=
    sum_nonneg fun j _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (weight_pos hρ _).le) (hP j)
  exact h.trans ((mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (positiveCoefficientSum_bound ρ Rc hρ hRc hsmall N A hA)
      (inv_nonneg.mpr hρ.le)) hs).trans_eq (by field_simp [hρ.ne']))

end EulerPressureCommutatorWeights

namespace EulerH6Pressure

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerSpatialSobolevInverse
  EulerJetProductBounds EulerPressureJetIdentities EulerPressureSpatialRegularity EulerPacketWeights

variable (period : ℝ) [Fact (0 < period)] {directions : Fin 4 → LiftTangent}

/-- The actual fixed-Sobolev external coefficient commutator has a bound using only the shifted pressure below the cutoff. -/
theorem commutatorBlock_weighted_shifted {s q : ℕ} {A : SmoothCoefficient period} {p : LiftL2 period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period directions s A)
    (P : EulerSpatialSobolevInverse.SpatialJet period directions s p)
    (N : ℕ) (hN : N+q ≤ s) (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hsmall : ρ*Rc ≤ 1/2)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K q l ≤ Rc^l*(l.factorial : ℝ)^2) :
    (∑ n ∈ Finset.range (N+1), weight ρ n * commutatorBlock K P q n) ≤
      2*Rc * ∑ j ∈ Finset.range N, ((j+1 : ℕ) : ℝ)*weight ρ (j+1)*blockNorm period P q j := by
  have h := Finset.sum_le_sum (s := Finset.range (N+1)) (fun n hn =>
    mul_le_mul_of_nonneg_left (commutatorBlock_bound K P (by have := Finset.mem_range.mp hn; omega : n+q ≤ s))
      (weight_pos hρ n).le)
  exact h.trans (EulerPressureCommutatorWeights.commutator_weighted_shifted ρ Rc hρ hRc hsmall N
    (coefficientBlock period K q) (blockNorm period P q)
    (fun _ => coefficientBlock_nonneg K) (fun _ => blockNorm_nonneg P) hcoeff)

end EulerH6Pressure
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual pressure commutators occurring in the Gevrey energy estimate. -/

noncomputable section

namespace EulerGevreyPressureEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerJetProductBounds EulerPacketWeights
  EulerSobolevGevreyOperators EulerBasePressureCommutator EulerGevreyPressureTransport EulerH6Nonlinear
  EulerSobolevTransportCommutator EulerSobolevCoefficientPressure EulerGevreyLowNorms

variable (period : ℝ) [Fact (0 < period)]

/-- The actual weighted H⁶ external pressure commutator norm. -/
def externalPressureNorm {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (ρ : ℝ) (p : SobolevSpace period s) : ℝ :=
  ∑ n ∈ Finset.range (N+1), weight ρ n * commutatorBlock K (toJet period p) 6 n

/-- The actual weighted L² base pressure commutator norm. -/
def basePressureNorm {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (p : SobolevSpace period s) : ℝ :=
  ∑ n : Fin (N+1), weight ρ n.val * basePressureBlock period K (toJet period p) n.val (by have := n.isLt; omega)

/-- Ordinary coefficient-product control for the actual external pressure commutator. -/
theorem externalPressureNorm_unshifted {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (p : SobolevSpace period s) :
    externalPressureNorm period K N ρ p ≤ weightedCoefficient period K 6 N ρ * weightedNorm period 6 N ρ p := by
  have hpoint (n : ℕ) (hn : n ≤ N) : commutatorBlock K (toJet period p) 6 n ≤
      leibnizConvolution (coefficientBlock period K 6) (blockNorm period (toJet period p) 6) n := by
    apply (commutatorBlock_bound K (toJet period p) (by omega : n+6 ≤ s)).trans
    exact sub_le_self _ (mul_nonneg (coefficientBlock_nonneg K) (blockNorm_nonneg _))
  have h := Finset.sum_le_sum (s := Finset.range (N+1)) (fun n hn =>
    mul_le_mul_of_nonneg_left (hpoint n (by have := Finset.mem_range.mp hn; omega)) (weight_pos hρ n).le)
  exact h.trans (EulerWeightedConvolution.unshifted_product_sum ρ hρ N _ _
    (fun _ => coefficientBlock_nonneg K) (fun _ => blockNorm_nonneg _))

/-- External pressure commutators use only shifted pressure orders strictly below the chosen cutoff. -/
theorem externalPressureNorm_shifted {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (hN : (N+1)+6 ≤ s) (ρ Rc : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc)
    (hsmall : ρ*Rc ≤ 1/2)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N+1 → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (p : SobolevSpace period s) :
    externalPressureNorm period K (N+1) ρ p ≤ 2*Rc*shiftedPressureNorm period N ρ p :=
  commutatorBlock_weighted_shifted period K (toJet period p) (N+1) hN ρ Rc hρ hRc hsmall hcoeff

/-- Actual base pressure commutators are controlled by the unshifted one-order-lower pressure norm. -/
theorem basePressureNorm_lower {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (p : SobolevSpace period s) :
    basePressureNorm period K N hN ρ p ≤ 448*baseCoefficientSum period K*weightedNorm period 5 N ρ p :=
  basePressure_weighted_bound period K (toJet period p) N hN ρ hρ

/-- The same actual base commutators can be controlled by an available H⁶ pressure bound. -/
theorem basePressureNorm_unshifted {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (p : SobolevSpace period s) :
    basePressureNorm period K N hN ρ p ≤ 448*baseCoefficientSum period K*weightedNorm period 6 N ρ p :=
  (basePressureNorm_lower period K N hN ρ hρ p).trans (mul_le_mul_of_nonneg_left
    (weightedNorm_mono period (by norm_num : 5 ≤ 6) N ρ hρ p)
    (mul_nonneg (by norm_num) (baseCoefficientSum_nonneg period K)))

/-- The actual nonlinear transport pressure has the required external commutator bound with no extra velocity order. -/
theorem nonlinear_externalPressure_bound {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : (N+1)+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N+1 → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    externalPressureNorm period K (N+1) ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (32*Rc*M*productConstant period 3)*weightedNorm period 6 (N+1) ρ u*weightedLoss period 6 (N+1) ρ v := by
  have hhalf : ρ*Rc ≤ 1/2 := by nlinarith [mul_nonneg hρ.le hRc]
  have hcN : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2 :=
    fun l hl hn => hcoeff l hl (by omega)
  have hp := transportPressure_shifted period hs K κ m c hc hpos N (by omega) ρ Rc M hρ hRc hM hbase hsmall hcN L hL u v
  exact (externalPressureNorm_shifted period K N hN ρ Rc hρ hRc hhalf hcoeff _).trans
    ((mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hRc)).trans_eq (by ring))

end EulerGevreyPressureEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact triangle inequalities for the actual finite Hilbert forcing families. -/

noncomputable section

namespace EulerWeightedForcingAlgebra

open EulerFiniteMetricEnergy EulerWeightedCylinderEnergy EulerPacketWeights

variable {α β H : Type*} [Fintype α] [Fintype β]
  [NormedAddCommGroup H]

/-- Triangle inequality for the root-of-sum-of-squares norm of actual finite Hilbert families. -/
theorem familyNorm_add_le (v w : β → H) : familyNorm (v+w) ≤ familyNorm v + familyNorm w := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg (familyNorm_nonneg v) (familyNorm_nonneg w), ?_⟩
  have hsq : familySquaredNorm (v+w) ≤ ∑ i : β, (‖v i‖+‖w i‖)^2 := by
    apply Finset.sum_le_sum
    intro i _
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (v i) (w i)) 2
  have heq : (∑ i : β, (‖v i‖+‖w i‖)^2) =
      familySquaredNorm v + 2*(∑ i : β, ‖v i‖*‖w i‖) + familySquaredNorm w := by
    simp only [familySquaredNorm, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  rw [heq] at hsq
  have hcs := family_cauchy_schwarz v w
  have hv := familyNorm_sq v
  have hw := familyNorm_sq w
  nlinarith

/-- Signs do not change the genuine Hilbert family norm. -/
theorem familyNorm_neg (v : β → H) : familyNorm (-v) = familyNorm v := by
  simp only [familyNorm, familySquaredNorm, Pi.neg_apply, norm_neg]

/-- Weighted forcing is subadditive without any cardinality factor. -/
theorem weightedForcingSum_add_le (ρ : ℝ) (hρ : 0 < ρ) (order : α → ℕ) (f g : α → β → H) :
    weightedForcingSum ρ order (f+g) ≤ weightedForcingSum ρ order f + weightedForcingSum ρ order g := by
  unfold weightedForcingSum
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  exact (mul_le_mul_of_nonneg_left (familyNorm_add_le (f i) (g i)) (weight_pos hρ (order i)).le).trans_eq (mul_add ..)

/-- Weighted forcing is invariant under the overall sign. -/
theorem weightedForcingSum_neg (ρ : ℝ) (order : α → ℕ) (f : α → β → H) :
    weightedForcingSum ρ order (-f) = weightedForcingSum ρ order f := by
  simp only [weightedForcingSum, Pi.neg_apply, familyNorm_neg]

/-- The forcing norm of a sum is controlled by the sum of the norms of its actual terms. -/
theorem weightedForcingSum_sum_le {ι : Type*} (ρ : ℝ) (hρ : 0 < ρ) (order : α → ℕ)
    (S : Finset ι) (f : ι → α → β → H) :
    weightedForcingSum ρ order (∑ i ∈ S, f i) ≤ ∑ i ∈ S, weightedForcingSum ρ order (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [weightedForcingSum, familyNorm, familySquaredNorm]
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (weightedForcingSum_add_le ρ hρ order (f i) (∑ j ∈ S, f j)).trans (add_le_add le_rfl ih)

end EulerWeightedForcingAlgebra
end
end EulerChunkUnit

section EulerChunkUnit

/-! Literal differentiated forcing arrays and their actual finite Gevrey norms. -/

noncomputable section

namespace EulerGevreyForcingComponents

open MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerPacketWeights EulerSobolevGevreyOperators
  EulerBaseWordMetric EulerFiniteMetricEnergy EulerWeightedCylinderEnergy EulerGevreyMetricComparison
  EulerSobolevWordLevel EulerSobolevTransportCommutator EulerGevreyPressureEnergy EulerBasePressureCommutator
  EulerGevreyBaseTransport

variable (period : ℝ) [Fact (0 < period)]

/-- A finite family of actual base-word derivatives is controlled by its genuine derivative-sum norm. -/
theorem forcing_le_jetSum {ι : Type*} [Fintype ι] (order : ι → ℕ) (ρ : ℝ) (hρ : 0 < ρ)
    (f : ι → LiftL2 period) (J : ∀ i, EulerSpatialSobolevInverse.SpatialJet period standardDirection 6 (f i)) :
    weightedForcingSum ρ order (fun i => baseWordValues period (J i)) ≤
      ∑ i, weight ρ (order i)*(J i).sobolevNorm := by
  apply Finset.sum_le_sum
  intro i _
  have h := familyNorm_le_sum_norm (baseWordValues period (J i))
  rw [sum_baseWordValues_norm] at h
  exact mul_le_mul_of_nonneg_left h (weight_pos hρ (order i)).le

/-- The actual differentiated order-zero source is controlled by its finite weighted Sobolev norm. -/
theorem sourceForcing_weighted_bound {s : ℕ} (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (f : SobolevSpace period s) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val) (energyValues period 6 N hN f) ≤ weightedNorm period 6 N ρ f := by
  have h := forcing_le_jetSum period (fun I : ExternalWord N => I.1.val) ρ hρ
    (fun I => (toJet period f).word I.2)
    (fun I => EulerH6Pressure.SpatialJet.derivativeJet (q := 6) (toJet period f) I.2 (by have := I.1.isLt; omega))
  have he : (∑ I : ExternalWord N, weight ρ I.1.val *
      (EulerH6Pressure.SpatialJet.derivativeJet (q := 6) (toJet period f) I.2 (by have := I.1.isLt; omega)).sobolevNorm) =
      ∑ I : ExternalWord N, weight ρ I.1.val * sumNorm period
        (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) f) := by
    apply Finset.sum_congr rfl
    intro I _
    rw [sumNorm_wordAtLevel]
  exact h.trans_eq (he.trans (weighted_word_sums period 6 N hN ρ f))

/-- The literal base derivatives of the external transport commutator. -/
def externalTransportForcing {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) : ExternalWord N → BaseWord 6 → LiftL2 period := fun I =>
  baseWordValues period (toJet period (externalCommutator period hs I.1.val I.2 (by have := I.1.isLt; omega) L hL u v))

/-- The actual external transport forcing is bounded by the already proved commutator norm. -/
theorem externalTransportForcing_bound {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (ρ : ℝ) (hρ : 0 < ρ) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val) (externalTransportForcing period hs N hN L hL u v) ≤
      weightedCommutatorNorm period hs N hN ρ L hL u v := by
  have h := forcing_le_jetSum period (fun I : ExternalWord N => I.1.val) ρ hρ _
    (fun I => toJet period (externalCommutator period hs I.1.val I.2 (by have := I.1.isLt; omega) L hL u v))
  simp only [← sumNorm_eq_jet] at h
  exact h.trans_eq (by simp only [Fintype.sum_sigma, weightedCommutatorNorm, Finset.mul_sum])

/-- The literal base derivatives of the actual external coefficient-pressure commutator. -/
def externalPressureForcing {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (hN : N+6 ≤ s) (p : SobolevSpace period s) : ExternalWord N → BaseWord 6 → LiftL2 period := fun I =>
  baseWordValues period (commutatorJet K (toJet period p) I.2 (by have := I.1.isLt; omega : I.1.val+6 ≤ s))

/-- The actual differentiated external pressure forcing is controlled by its proved H⁶ commutator sum. -/
theorem externalPressureForcing_bound {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (p : SobolevSpace period s) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val) (externalPressureForcing period K N hN p) ≤
      externalPressureNorm period K N ρ p := by
  have h := forcing_le_jetSum period (fun I : ExternalWord N => I.1.val) ρ hρ _
    (fun I => commutatorJet K (toJet period p) I.2 (by have := I.1.isLt; omega : I.1.val+6 ≤ s))
  apply h.trans_eq
  rw [Fintype.sum_sigma, externalPressureNorm, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro n _
  rw [commutatorBlock, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [sobolevSize_eq period (commutatorJet K (toJet period p) w (by have := n.isLt; omega : n.val+6 ≤ s))]

/-- At order zero the genuine Sobolev size is exactly the L² norm. -/
theorem sobolevSize_order_zero (f : LiftL2 period) :
    sobolevSize period (directions := standardDirection) 0 f = ‖f‖ := by
  exact sobolevSize_eq period (EulerSpatialSobolevInverse.SpatialJet.zero f)

/-- The literal base derivative commutator of G with each external pressure derivative. -/
def basePressureForcing {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (p : SobolevSpace period s) : ExternalWord N → BaseWord 6 → LiftL2 period := fun I a =>
  (EulerSpatialSobolevInverse.SpatialJet.multiply K
    (EulerH6Pressure.SpatialJet.derivativeJet (q := 6) (toJet period p) I.2 (by have := I.1.isLt; omega))).word a.2 -
    A.operator ((EulerH6Pressure.SpatialJet.derivativeJet (q := 6) (toJet period p) I.2 (by have := I.1.isLt; omega)).word a.2)

/-- At each external word, summing the actual base commutator norms gives the base-pressure block expression. -/
theorem basePressureForcing_family_bound {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (p : SobolevSpace period s) (I : ExternalWord N) :
    familyNorm (basePressureForcing period K N hN p I) ≤
      ∑ r ∈ Finset.range 7, commutatorBlock K
        (EulerH6Pressure.SpatialJet.derivativeJet (q := 6) (toJet period p) I.2 (by have := I.1.isLt; omega)) 0 r := by
  apply (familyNorm_le_sum_norm _).trans_eq
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro r _
  simp only [commutatorBlock, sobolevSize_order_zero, basePressureForcing]

/-- The actual base pressure forcing is controlled by the previously proved lower-order pressure commutator norm. -/
theorem basePressureForcing_bound {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ) (p : SobolevSpace period s) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val) (basePressureForcing period K N hN p) ≤
      basePressureNorm period K N hN ρ p := by
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (ExternalWord N))) (fun I _ =>
    mul_le_mul_of_nonneg_left (basePressureForcing_family_bound period K N hN p I) (weight_pos hρ I.1.val).le)
  exact h.trans_eq (by simp only [Fintype.sum_sigma, basePressureNorm, basePressureBlock, Finset.mul_sum])

end EulerGevreyForcingComponents
end
end EulerChunkUnit

section EulerChunkUnit

/-! Complete finite-cutoff pressure commutator bounds for both actual source components. -/

noncomputable section

namespace EulerGevreyPressureEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerJetProductBounds EulerPacketWeights
  EulerSobolevGevreyOperators EulerBasePressureCommutator EulerGevreyPressureTransport EulerH6Nonlinear
  EulerSobolevTransportCommutator EulerSobolevCoefficientPressure EulerGevreyLowNorms

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- Monotonicity of the actual coefficient derivative blocks in their fixed Sobolev index. -/
theorem coefficientBlock_mono {s p q : ℕ} (hpq : p ≤ q) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A) (n : ℕ) :
    coefficientBlock period K p n ≤ coefficientBlock period K q n := by
  apply mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hpq)
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega : p+1 ≤ q+1))
      (fun r _ _ => (boundLevel_nonneg K : 0 ≤ boundLevel period K (n+r))))
    (Finset.sum_nonneg (fun r _ => (boundLevel_nonneg K : 0 ≤ boundLevel period K (n+r))))
    (pow_nonneg (by norm_num) q)

/-- The actual nonlinear external pressure commutator bound includes the zero-cutoff case. -/
theorem nonlinear_externalPressure_bound_all {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    externalPressureNorm period K N ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (32*Rc*M*productConstant period 3)*weightedNorm period 6 N ρ u*weightedLoss period 6 N ρ v := by
  cases N with
  | zero => simp [externalPressureNorm, weightedLoss, commutatorBlock_zero]
  | succ N => exact nonlinear_externalPressure_bound period hs K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff L hL u v

/-- Actual base transport-pressure commutators are bounded by the product of the two velocity energies at the same cutoff. -/
theorem nonlinear_basePressure_bound {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 5 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    basePressureNorm period K0 N hN ρ (transportPressure period hs K κ m c hc hpos L hL u v) ≤
      (448*baseCoefficientSum period K0)*(8*M*(5460*lowerProductConstant period 3))*
        weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v := by
  have hc5 : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 5 l ≤ Rc^l*(l.factorial : ℝ)^2 :=
    fun l hl hn => (coefficientBlock_mono period (by norm_num : 5 ≤ 6) K l).trans (hcoeff l hl hn)
  have hp := transportPressure_lower period hs K κ m c hc hpos N (by omega) ρ Rc M hρ hRc hM hbase hsmall hc5 L hL u v
  exact (basePressureNorm_lower period K0 N hN ρ hρ _).trans
    ((mul_le_mul_of_nonneg_left hp (mul_nonneg (by norm_num) (baseCoefficientSum_nonneg period K0))).trans_eq (by ring))

/-- Both actual commutators of the order-zero pressure are controlled by the unshifted source norm. -/
theorem source_pressure_commutators {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (f : SobolevSpace period s) :
    externalPressureNorm period K N ρ (pressureSobolevOperator period K κ m c hc hpos f) +
      basePressureNorm period K0 N hN ρ (pressureSobolevOperator period K κ m c hc hpos f) ≤
      (2*M*(weightedCoefficient period K 6 N ρ + 448*baseCoefficientSum period K0))*weightedNorm period 6 N ρ f := by
  have he := externalPressureNorm_unshifted period K N hN ρ hρ (pressureSobolevOperator period K κ m c hc hpos f)
  have hb := basePressureNorm_unshifted period K0 N hN ρ hρ (pressureSobolevOperator period K κ m c hc hpos f)
  have hp := weightedNorm_pressure period K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase hsmall hcoeff f
  have hsum := add_le_add he hb
  rw [← add_mul] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left hp (add_nonneg
    (weightedCoefficient_nonneg period K 6 N ρ hρ)
    (mul_nonneg (by norm_num) (baseCoefficientSum_nonneg period K0)))).trans_eq (by ring))

end EulerGevreyPressureEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual differentiated correction forcing and its cutoff-independent nonlinear bound. -/

noncomputable section

namespace EulerGevreyCorrectionForcing

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerPacketWeights EulerSobolevGevreyOperators
  EulerBaseWordMetric EulerFiniteMetricEnergy EulerWeightedCylinderEnergy EulerGevreyMetricComparison
  EulerSobolevWordLevel EulerSobolevTransportCommutator EulerGevreyPressureEnergy EulerBasePressureCommutator
  EulerGevreyBaseTransport EulerGevreyForcingComponents EulerWeightedForcingAlgebra
  EulerGevreyPressureTransport EulerSobolevCoefficientPressure EulerH6Nonlinear EulerBaseTransportL2

variable (period : ℝ) [Fact (0 < period)]

/-- The seven literal commutator/source terms after external and base differentiation of equation (17).
The two pressure arguments are the positive projected inverses; the PDE pressure has the opposite sign. -/
def correctionForcing {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f p0 p1 : SobolevSpace period s) : ExternalWord N → BaseWord 6 → LiftL2 period :=
  -energyValues period 6 N hN f + -externalTransportForcing period hs N hN L hL u v +
    -baseTransportForcing period N hN L hL u v + externalPressureForcing period K N hN p0 +
    basePressureForcing period K0 N hN p0 + externalPressureForcing period K N hN p1 +
    basePressureForcing period K0 N hN p1

/-- The triangle inequality for seven actual forcing arrays has coefficient one. -/
theorem forcing_seven_le {α β H : Type*} [Fintype α] [Fintype β] [NormedAddCommGroup H]
    (ρ : ℝ) (hρ : 0 < ρ) (order : α → ℕ) (a b c d e f g : α → β → H) :
    weightedForcingSum ρ order (a+b+c+d+e+f+g) ≤ weightedForcingSum ρ order a + weightedForcingSum ρ order b +
      weightedForcingSum ρ order c + weightedForcingSum ρ order d + weightedForcingSum ρ order e +
      weightedForcingSum ρ order f + weightedForcingSum ρ order g := by
  have h1 := weightedForcingSum_add_le ρ hρ order a b
  have h2 := weightedForcingSum_add_le ρ hρ order (a+b) c
  have h3 := weightedForcingSum_add_le ρ hρ order (a+b+c) d
  have h4 := weightedForcingSum_add_le ρ hρ order (a+b+c+d) e
  have h5 := weightedForcingSum_add_le ρ hρ order (a+b+c+d+e) f
  have h6 := weightedForcingSum_add_le ρ hρ order (a+b+c+d+e+f) g
  linarith

/-- All actual forcing components satisfy their derived bounds on finite Sobolev fields. -/
theorem correctionForcing_raw_bound {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (ρ : ℝ) (hρ : 0 < ρ)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f p0 p1 : SobolevSpace period s) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val) (correctionForcing period hs K K0 N hN L hL u v f p0 p1) ≤
      weightedNorm period 6 N ρ f + (4*productConstant period 3)*ρ⁻¹*weightedNorm period 6 N ρ u*weightedLoss period 6 N ρ v +
      (5461*baseTransportConstant period)*weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v +
      externalPressureNorm period K N ρ p0 + basePressureNorm period K0 N hN ρ p0 +
      externalPressureNorm period K N ρ p1 + basePressureNorm period K0 N hN ρ p1 := by
  have h := forcing_seven_le ρ hρ (fun I : ExternalWord N => I.1.val)
    (-energyValues period 6 N hN f) (-externalTransportForcing period hs N hN L hL u v)
    (-baseTransportForcing period N hN L hL u v) (externalPressureForcing period K N hN p0)
    (basePressureForcing period K0 N hN p0) (externalPressureForcing period K N hN p1)
    (basePressureForcing period K0 N hN p1)
  simp only [weightedForcingSum_neg] at h
  have hS := sourceForcing_weighted_bound period N hN ρ hρ f
  have hE := (externalTransportForcing_bound period hs N hN ρ hρ L hL u v).trans
    (weightedCommutator_bound period hs N hN ρ hρ L hL u v)
  have hB := baseTransportForcing_weighted_bound period N hN ρ hρ L hL u v
  have hP0 := externalPressureForcing_bound period K N hN ρ hρ p0
  have hQ0 := basePressureForcing_bound period K0 N hN ρ hρ p0
  have hP1 := externalPressureForcing_bound period K N hN ρ hρ p1
  have hQ1 := basePressureForcing_bound period K0 N hN ρ hρ p1
  exact h.trans (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add hS hE) hB) hP0) hQ0) hP1) hQ1)

/-- The full actual forcing with both genuine projected pressure solves obeys the spatial part of equation (19).
Every velocity derivative in the bound lies at or below the chosen cutoff. -/
theorem correctionForcing_bound {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (N : ℕ) (hN : N+6 ≤ s) (ρ Rc M : ℝ) (hρ : 0 < ρ) (hRc : 0 ≤ Rc) (hM : 1 ≤ M)
    (hbase5 : (EulerH6Pressure.CoefficientJet.restrict K 5 (by omega)).pressureConstant c ≤ M)
    (hbase6 : (EulerH6Pressure.CoefficientJet.restrict K 6 (by omega)).pressureConstant c ≤ M)
    (hsmall : 4*M*(ρ*Rc) ≤ 1)
    (hcoeff : ∀ l, 1 ≤ l → l ≤ N → coefficientBlock period K 6 l ≤ Rc^l*(l.factorial : ℝ)^2)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f : SobolevSpace period s) :
    weightedForcingSum ρ (fun I : ExternalWord N => I.1.val)
      (correctionForcing period hs K K0 N hN L hL u v f
        (pressureSobolevOperator period K κ m c hc hpos f) (transportPressure period hs K κ m c hc hpos L hL u v)) ≤
      (1+2*M*(weightedCoefficient period K 6 N ρ + 448*baseCoefficientSum period K0))*weightedNorm period 6 N ρ f +
      (5461*baseTransportConstant period + (448*baseCoefficientSum period K0)*(8*M*(5460*lowerProductConstant period 3)))*
        weightedNorm period 6 N ρ u*weightedNorm period 6 N ρ v +
      ((4*productConstant period 3)*ρ⁻¹ + 32*Rc*M*productConstant period 3)*
        weightedNorm period 6 N ρ u*weightedLoss period 6 N ρ v := by
  let p0 := pressureSobolevOperator period K κ m c hc hpos f
  let p1 := transportPressure period hs K κ m c hc hpos L hL u v
  have h := correctionForcing_raw_bound period hs K K0 N hN ρ hρ L hL u v f p0 p1
  have hp0 := source_pressure_commutators period K K0 κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase6 hsmall hcoeff f
  have hp1e := nonlinear_externalPressure_bound_all period hs K κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase6 hsmall hcoeff L hL u v
  have hp1b := nonlinear_basePressure_bound period hs K K0 κ m c hc hpos N hN ρ Rc M hρ hRc hM hbase5 hsmall hcoeff L hL u v
  change externalPressureNorm period K N ρ p0 + basePressureNorm period K0 N hN ρ p0 ≤ _ at hp0
  change externalPressureNorm period K N ρ p1 ≤ _ at hp1e
  change basePressureNorm period K0 N hN ρ p1 ≤ _ at hp1b
  nlinarith only [h, hp0, hp1e, hp1b]

end EulerGevreyCorrectionForcing
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual asymmetric Sobolev transport map needed for the parabolic source upgrade. -/

noncomputable section

namespace EulerAsymmetricTransport

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevL2Product EulerSobolevTransport
  EulerGevreyOrderZero
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance asymmetricGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance asymmetricSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Actual transport Hs×H^(s+1)→Hs; the coefficient velocity needs no extra derivative. -/
def asymmetricTransport {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    SobolevSpace period s →L[ℝ] SobolevSpace period (s+1) →L[ℝ] SobolevSpace period s :=
  ∑ i : Fin 4, (productHqBilinear period hs (L i) (hL i)).bilinearComp
    (ContinuousLinearMap.id ℝ (SobolevSpace period s)) (derivativeOperator period s i)

/-- The literal scalar-times-derivative formula of asymmetric transport. -/
theorem asymmetricTransport_apply {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u : SobolevSpace period s) (v : SobolevSpace period (s+1)) :
    asymmetricTransport period hs L hL u v = ∑ i : Fin 4,
      productHq period hs (L i) (hL i) u (derivativeOperator period s i v) := by
  simp only [asymmetricTransport, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.id_apply, productHqBilinear_apply]

/-- The asymmetric map agrees with the already constructed genuine transport on common inputs. -/
theorem asymmetricTransport_eq {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    asymmetricTransport period hs L hL (truncateOperator period s u) v = transportBilinear period hs L hL u v := by
  rw [asymmetricTransport_apply, transportBilinear_apply]

/-- The background-drift expression is the same actual asymmetric transport operator. -/
theorem asymmetricTransport_eq_background {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u : SobolevSpace period s) (v : SobolevSpace period (s+1)) :
    asymmetricTransport period hs L hL u v = backgroundDrift period hs L hL v u := by
  rw [asymmetricTransport_apply]
  rfl

/-- The genuine asymmetric transport bound needed to multiply a bounded Hs path with an L²-time H^(s+1) path. -/
theorem asymmetricTransport_bound {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u : SobolevSpace period s) (v : SobolevSpace period (s+1)) :
    ‖asymmetricTransport period hs L hL u v‖ ≤ 4*sobolevProductConstant period s*‖u‖*‖v‖ := by
  rw [asymmetricTransport_apply]
  have h := (norm_sum_le _ _).trans (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 4))) (fun i _ =>
    (productHq_norm period hs (L i) (hL i) u (derivativeOperator period s i v)).trans
      (mul_le_mul_of_nonneg_left (derivativeOperator_bound period i v)
        (mul_nonneg (sobolevProductConstant_nonneg period s) (norm_nonneg u)))))
  exact h.trans_eq (by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring)

/-- Operator-norm control of the actual asymmetric transport bilinear map. -/
theorem asymmetricTransport_norm {s : ℕ} (hs : 6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1) :
    ‖asymmetricTransport period hs L hL‖ ≤ 4*sobolevProductConstant period s := by
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (by norm_num) (sobolevProductConstant_nonneg period s))
  intro u
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (mul_nonneg (by norm_num)
    (sobolevProductConstant_nonneg period s)) (norm_nonneg u))
  intro v
  exact asymmetricTransport_bound period hs L hL u v

end EulerAsymmetricTransport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact consistency of actual products, transport, and pressure across the Sobolev scale. -/

noncomputable section

namespace EulerSobolevNonlinearCompatibility

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevL2Product EulerSobolevTransport EulerAsymmetricTransport
  EulerSobolevCoefficientPressure EulerGevreyOrderZero EulerCorrectionOperators EulerVectorCylinder
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

local instance nonlinearCompatGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance nonlinearCompatSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance
local instance nonlinearCompatBilinearGroup (q : ℕ) : SeminormedAddCommGroup
    (SobolevSpace period q →L[ℝ] SobolevSpace period q →L[ℝ] SobolevSpace period q) := inferInstance

/-- Actual Sobolev products restrict to the same pointwise product at every lower algebra level. -/
theorem restrict_productHq {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hqp : q ≤ p)
    (L : Vector3 →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (u v : SobolevSpace period p) :
    restrictOperator period hqp (productHq period hp L hL u v) =
      productHq period hq L hL (restrictOperator period hqp u) (restrictOperator period hqp v) := by
  apply value_injective period
  rw [value_restrictOperator, productHq_value, productHq_value, value_restrictOperator]
  exact scalarProduct_of_value_eq period (by omega : 3 ≤ p) (by omega : 3 ≤ q) L u
    (restrictOperator period hqp u) rfl (value period v)

/-- Actual asymmetric transport restricts to the identical lower-order nonlinear field. -/
theorem restrict_asymmetricTransport {p q : ℕ} (hp : 6 ≤ p) (hq : 6 ≤ q) (hqp : q ≤ p)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u : SobolevSpace period p) (v : SobolevSpace period (p+1)) :
    restrictOperator period hqp (asymmetricTransport period hp L hL u v) =
      asymmetricTransport period hq L hL (restrictOperator period hqp u)
        (restrictOperator period (Nat.succ_le_succ hqp) v) := by
  simp only [asymmetricTransport_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [restrict_productHq period hp hq hqp (L i) (hL i) u (derivativeOperator period p i v),
    restrictOperator_derivative period hqp i v]

/-- The genuine pointwise coefficient action is independent of the chosen Sobolev order. -/
theorem restrict_coefficient {p q : ℕ} (hqp : q ≤ p) {A : SmoothCoefficient period}
    (KP : CoefficientJet period standardDirection p A) (KQ : CoefficientJet period standardDirection q A)
    (u : SobolevSpace period p) :
    restrictOperator period hqp (coefficientSobolevOperator period KP u) =
      coefficientSobolevOperator period KQ (restrictOperator period hqp u) := by
  apply value_injective period
  rw [value_restrictOperator, coefficientSobolevOperator_value, coefficientSobolevOperator_value, value_restrictOperator]

/-- The actual coercive pressure solve agrees at every Sobolev order by its unique L² value. -/
theorem restrict_pressure {p q : ℕ} (hqp : q ≤ p) {A : SmoothCoefficient period}
    (KP : CoefficientJet period standardDirection p A) (KQ : CoefficientJet period standardDirection q A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ) (u : SobolevSpace period p) :
    restrictOperator period hqp (pressureSobolevOperator period KP κ m c hc hpos u) =
      pressureSobolevOperator period KQ κ m c hc hpos (restrictOperator period hqp u) := by
  apply value_injective period
  rw [value_restrictOperator, pressureSobolevOperator_value, pressureSobolevOperator_value, value_restrictOperator]

/-- The projected Euler forcing is exactly consistent across the finite Sobolev scale. -/
theorem restrict_projectedSource {p q : ℕ} (hqp : q ≤ p) {A : SmoothCoefficient period}
    (KP : CoefficientJet period standardDirection p A) (KQ : CoefficientJet period standardDirection q A)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ) (u : SobolevSpace period p) :
    restrictOperator period hqp (projectedSourceOperator period KP κ m c hc hpos u) =
      projectedSourceOperator period KQ κ m c hc hpos (restrictOperator period hqp u) := by
  apply value_injective period
  rw [value_restrictOperator, projectedSourceOperator_value, projectedSourceOperator_value, value_restrictOperator]

/-- The actual order-zero algebraic term as a bilinear map on one complete Sobolev level. -/
def algebraicAtBilinear {s : ℕ} (hs : 6 ≤ s)
    (C : Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s) :
    SobolevSpace period s →L[ℝ] SobolevSpace period s →L[ℝ] SobolevSpace period s :=
  ∑ i : Fin 3, postcompose (C i) (productHqBilinear period hs (coordinate 3 i) (coordinate_norm_le 3 i))

/-- This bilinear map is precisely the already bounded order-zero Euler term. -/
theorem algebraicAtBilinear_apply {s : ℕ} (hs : 6 ≤ s)
    (C : Fin 3 → SobolevSpace period s →L[ℝ] SobolevSpace period s) (u v : SobolevSpace period s) :
    algebraicAtBilinear period hs C u v = algebraicAt period hs C u v := by
  simp only [algebraicAtBilinear, sum_apply, postcompose_apply, productHqBilinear_apply, algebraicAt]

end EulerSobolevNonlinearCompatibility
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact spatial differentiation of the actual nonlinear correction equation. -/

noncomputable section

namespace EulerGevreyDifferentiatedEquation

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerH6Pressure EulerBaseWordMetric EulerGevreyMetricComparison
  EulerSobolevWordLevel EulerSobolevTransport EulerSobolevTransportCommutator
  EulerSobolevBaseCommutator EulerTransportL2Bilinear EulerGevreyBaseTransport
  EulerGevreyForcingComponents EulerGevreyCorrectionForcing EulerSobolevCoefficientPressure

variable (period : ℝ) [Fact (0 < period)]

local instance diffEqGroup (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance
local instance diffEqSpace (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- The actual continuous linear map taking one external and one base derivative word. -/
def energyWordOperator {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (I : ExternalWord N) (a : BaseWord q) :
    SobolevSpace period s →L[ℝ] LiftL2 period :=
  ((valueOperator period 0).comp
    (wordAtLevel period (s := q) 0 a.1.val a.2 (by have := a.1.isLt; omega))).comp
    (wordAtLevel period (s := s) q I.1.val I.2 (by have := I.1.isLt; omega))

/-- This continuous operator is exactly the genuine jet word in the metric energy. -/
theorem energyWordOperator_apply {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (I : ExternalWord N) (a : BaseWord q)
    (u : SobolevSpace period s) :
    energyWordOperator period q N hN I a u = energyValues period q N hN u I a := by
  change value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega)
    (wordAtLevel period q I.1.val I.2 (by have := I.1.isLt; omega) u)) = _
  rw [wordAtLevel_value]
  exact EulerPressureJetIdentities.SpatialJet.word_unique
    (toJet period (wordAtLevel period q I.1.val I.2 (by have := I.1.isLt; omega) u))
    (EulerH6Pressure.SpatialJet.derivativeJet (q := q) (toJet period u) I.2 (by have := I.1.isLt; omega))
    (wordAtLevel_value period q I.1.val I.2 (by have := I.1.isLt; omega) u)
    (by have := a.1.isLt; omega) (by have := a.1.isLt; omega) a.2

/-- Genuine energy words are linear in the differentiated field. -/
theorem energyValues_add {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (u v : SobolevSpace period s) :
    energyValues period q N hN (u+v) = energyValues period q N hN u + energyValues period q N hN v := by
  funext I a
  simp only [← energyWordOperator_apply, map_add, Pi.add_apply]

/-- Genuine energy words commute with subtraction. -/
theorem energyValues_sub {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (u v : SobolevSpace period s) :
    energyValues period q N hN (u-v) = energyValues period q N hN u - energyValues period q N hN v := by
  funext I a
  simp only [← energyWordOperator_apply, map_sub, Pi.sub_apply]

/-- The literal undifferentiated transport acting on the final external/base derivative. -/
def topTransport {s : ℕ} (N : ℕ) (hN : N+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (u v : SobolevSpace period (s+1)) :
    ExternalWord N → BaseWord 6 → LiftL2 period := fun I a =>
  transportL2Bilinear period (by norm_num : 3 ≤ 7) L
    (restrictOperator period (by omega : 7 ≤ s+1) u)
    (wordAtLevel period 1 a.1.val a.2 (by have := a.1.isLt; omega)
      (wordAtLevel period 7 I.1.val I.2 (by have := I.1.isLt; omega) v))

/-- External and base transport commutators telescope to the exact differentiated transport. -/
theorem transport_telescope {s : ℕ} (hs : 6 ≤ s) (N : ℕ) (hN : N+6 ≤ s)
    (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) :
    externalTransportForcing period hs N hN L hL u v + baseTransportForcing period N hN L hL u v =
      energyValues period 6 N hN (transportBilinear period hs L hL u v) - topTransport period N hN L u v := by
  funext I a
  let D := (valueOperator period 0).comp
    (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega : a.1.val+0 ≤ 6))
  let X := wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) (transportBilinear period hs L hL u v)
  let Y := transportBilinear period (by norm_num : 6 ≤ 6) L hL
    (restrictOperator period (by omega : 7 ≤ s+1) u)
    (wordAtLevel period 7 I.1.val I.2 (by have := I.1.isLt; omega) v)
  let Z := topTransport period N hN L u v I a
  have he : externalTransportForcing period hs N hN L hL u v I a =
      D (externalCommutator period hs I.1.val I.2 (by have := I.1.isLt; omega) L hL u v) := by
    symm
    exact wordAtLevel_value period 0 a.1.val a.2 (by have := a.1.isLt; omega) _
  have hext : externalCommutator period hs I.1.val I.2 (by have := I.1.isLt; omega) L hL u v = X-Y :=
    externalCommutator_apply period hs I.1.val I.2 (by have := I.1.isLt; omega) L hL u v
  have he' : externalTransportForcing period hs N hN L hL u v I a = D X-D Y :=
    he.trans ((congrArg D hext).trans (map_sub D X Y))
  have hb : baseTransportForcing period N hN L hL u v I a = D Y-Z :=
    baseCommutator_apply period a.1.val (by have := a.1.isLt; omega) a.2 L hL
      (restrictOperator period (by omega : 7 ≤ s+1) u)
      (wordAtLevel period 7 I.1.val I.2 (by have := I.1.isLt; omega) v)
  have hx : energyValues period 6 N hN (transportBilinear period hs L hL u v) I a = D X :=
    (energyWordOperator_apply period 6 N hN I a (transportBilinear period hs L hL u v)).symm
  change externalTransportForcing period hs N hN L hL u v I a +
    baseTransportForcing period N hN L hL u v I a =
      energyValues period 6 N hN (transportBilinear period hs L hL u v) I a-Z
  calc
    _ = (D X-D Y)+(D Y-Z) := congrArg₂ (fun x y : LiftL2 period => x+y) he' hb
    _ = D X-Z := by abel
    _ = _ := congrArg (fun x : LiftL2 period => x-Z) hx.symm

/-- Taking a word of the actual coefficient operator gives the word of its genuine product jet. -/
theorem coefficient_word {s n : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (p : SobolevSpace period s) (hn : n ≤ s) (w : Fin n → Fin 4) :
    (toJet period (coefficientSobolevOperator period K p)).word w =
      (EulerSpatialSobolevInverse.SpatialJet.multiply K (toJet period p)).word w :=
  EulerPressureJetIdentities.SpatialJet.word_unique _ _ (coefficientSobolevOperator_value period K p) hn hn w

/-- The external pressure commutator is the actual difference of two Sobolev coefficient products. -/
theorem externalPressure_as_difference {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (p : SobolevSpace period s) (I : ExternalWord N) (a : BaseWord 6) :
    externalPressureForcing period K N hN p I a =
      value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega)
        (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) (coefficientSobolevOperator period K p) -
          coefficientSobolevOperator period K0 (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) p))) := by
  rw [wordAtLevel_value]
  apply EulerPressureJetIdentities.SpatialJet.word_unique _ _ _ (by have := a.1.isLt; omega)
    (by have := a.1.isLt; omega) a.2
  change _ = valueOperator period 6 (_ - _)
  rw [map_sub]
  change _ = value period (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega)
    (coefficientSobolevOperator period K p)) - value period
      (coefficientSobolevOperator period K0 (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) p))
  apply congrArg₂ (fun x y : LiftL2 period => x-y)
  · symm
    exact (wordAtLevel_value period 6 I.1.val I.2 (by have := I.1.isLt; omega)
      (coefficientSobolevOperator period K p)).trans (coefficient_word period K p (by have := I.1.isLt; omega) I.2)
  · symm
    exact (coefficientSobolevOperator_value period K0
      (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) p)).trans
      (congrArg A.operator (wordAtLevel_value period 6 I.1.val I.2 (by have := I.1.isLt; omega) p))

/-- The base pressure commutator is the actual differentiated product minus its top coefficient action. -/
theorem basePressure_as_difference {s : ℕ} {A : SmoothCoefficient period}
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (p : SobolevSpace period s) (I : ExternalWord N) (a : BaseWord 6) :
    basePressureForcing period K0 N hN p I a =
      value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega)
        (coefficientSobolevOperator period K0 (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) p))) -
          A.operator (energyValues period 6 N hN p I a) := by
  rw [wordAtLevel_value]
  apply congrArg (fun z => z - A.operator (energyValues period 6 N hN p I a))
  apply EulerPressureJetIdentities.SpatialJet.word_unique _ _ _ (by have := a.1.isLt; omega)
    (by have := a.1.isLt; omega) a.2
  rw [coefficientSobolevOperator_value, wordAtLevel_value]

/-- External and base coefficient commutators telescope to the exact differentiated pressure term. -/
theorem pressure_telescope {s : ℕ} {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (p : SobolevSpace period s) :
    externalPressureForcing period K N hN p + basePressureForcing period K0 N hN p =
      energyValues period 6 N hN (coefficientSobolevOperator period K p) -
        (fun I a => A.operator (energyValues period 6 N hN p I a)) := by
  funext I a
  change externalPressureForcing period K N hN p I a + basePressureForcing period K0 N hN p I a =
    energyValues period 6 N hN (coefficientSobolevOperator period K p) I a - A.operator (energyValues period 6 N hN p I a)
  rw [externalPressure_as_difference period K K0 N hN p I a,
    basePressure_as_difference period K0 N hN p I a]
  rw [← energyWordOperator_apply period 6 N hN I a (coefficientSobolevOperator period K p)]
  let D := (valueOperator period 0).comp
    (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega : a.1.val+0 ≤ 6))
  let X := wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) (coefficientSobolevOperator period K p)
  let Y := coefficientSobolevOperator period K0 (wordAtLevel period 6 I.1.val I.2 (by have := I.1.isLt; omega) p)
  let Z := A.operator (energyValues period 6 N hN p I a)
  change D (X-Y) + (D Y-Z) = D X-Z
  rw [map_sub]
  abel

/-- The seven bounded forcing terms are exactly the remainder in the differentiated actual correction equation. -/
theorem correction_differentiated_identity {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : EulerSpatialSobolevInverse.CoefficientJet period standardDirection s A)
    (K0 : EulerSpatialSobolevInverse.CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (L : Fin 4 → Vector3 →L[ℝ] ℝ) (hL : ∀ i, ‖L i‖ ≤ 1)
    (u v : SobolevSpace period (s+1)) (f p0 p1 : SobolevSpace period s) :
    energyValues period 6 N hN (transportBilinear period hs L hL u v + f -
      coefficientSobolevOperator period K p0 - coefficientSobolevOperator period K p1) =
      topTransport period N hN L u v - (fun I a => A.operator (energyValues period 6 N hN (p0+p1) I a)) -
        correctionForcing period hs K K0 N hN L hL u v f p0 p1 := by
  have ht := transport_telescope period hs N hN L hL u v
  have hp0 := pressure_telescope period K K0 N hN p0
  have hp1 := pressure_telescope period K K0 N hN p1
  simp only [energyValues_sub, energyValues_add]
  funext I a
  have ht' := congrFun (congrFun ht I) a
  have hp0' := congrFun (congrFun hp0 I) a
  have hp1' := congrFun (congrFun hp1 I) a
  simp only [Pi.add_apply, Pi.sub_apply] at ht' hp0' hp1'
  simp only [correctionForcing, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, map_add]
  rw [eq_sub_iff_add_eq] at ht' hp0' hp1'
  rw [← ht', ← hp0', ← hp1']
  abel

end EulerGevreyDifferentiatedEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every available finite derivative word of the actual viscous mild solution satisfies its differentiated L² equation. -/

noncomputable section

namespace EulerMildWordEquation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerVolterraConvolution EulerDuhamelDifferentiation
  EulerMildEquationBridge EulerSobolevWordBlocks
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Applying a bounded linear spatial map to an actual continuous Sobolev time path. -/
def mapPath {p q : ℕ} (T : ℝ) (A : SobolevSpace period q →L[ℝ] SobolevSpace period p)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) : C(Icc (0 : ℝ) T, SobolevSpace period p) :=
  ⟨fun t => A (u t), A.continuous.comp u.continuous⟩

/-- Every bounded heat-commuting spatial map commutes with the actual Duhamel integral. -/
theorem map_duhamel {p q : ℕ} (A : SobolevSpace period q →L[ℝ] SobolevSpace period p)
    (hA : ∀ v u, A (heatOperator period q v u) = heatOperator period p v (A u))
    (ν T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : ℝ) :
    A (duhamel period ν T hT f t) = duhamel period ν T hT (mapPath period T A f) t := by
  unfold duhamel
  rw [← A.intervalIntegral_comp_comm ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable 0 t)]
  apply intervalIntegral.integral_congr
  intro s _
  exact hA _ _

/-- The gained-kernel mild formula implies the ordinary Duhamel formula at the lower Sobolev order. -/
theorem viscous_mild_truncated_formula {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q + 1))
    (F : Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q + 1) => F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (t : Icc (0 : ℝ) T) :
    truncateOperator period q (u t) = heatFlow period q ν t.val (truncateOperator period q u₀) +
      duhamel period ν T hT (pathNonlinearity T F hF u) t.val := by
  let f := pathNonlinearity T F hF u
  have hc := truncate_heatConvolution period ν hν T hT f t
  rw [convolution_eq_interval T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
    (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
    (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
    (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t] at hc
  rw [hsol t, map_add, truncate_heatOperator]
  change heatFlow period q ν t.val (truncateOperator period q u₀) +
    truncateOperator period q (∫ r in (0 : ℝ)..t.val,
      heatKernel period q ν hν r (extendPath T hT f (t.val-r))) = _
  rw [hc]

/-- Any bounded heat-commuting derivative block of the constructed mild solution satisfies its actual L² evolution. -/
theorem viscous_mild_block_hasDerivAt {p q : ℕ} (hp : 2 ≤ p)
    (A : SobolevSpace period q →L[ℝ] SobolevSpace period p)
    (hA : ∀ v u, A (heatOperator period q v u) = heatOperator period p v (A u))
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T) (u₀ : SobolevSpace period (q + 1))
    (F : Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q + 1) => F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (A (truncateOperator period q (extendPath T hT u r))))
      (ν • laplacianEvaluation period p hp (A (truncateOperator period q (u ⟨t, ht.1.le, ht.2.le⟩))) +
        value period (A (F ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩)))) t := by
  let f := pathNonlinearity T F hF u
  let v := mapPath period T (A.comp (truncateOperator period q)) u
  have hv : ∀ s : Icc (0 : ℝ) T, v s = heatFlow period p ν s.val (A (truncateOperator period q u₀)) +
      duhamel period ν T hT (mapPath period T A f) s.val := by
    intro s
    change A (truncateOperator period q (u s)) = _
    rw [viscous_mild_truncated_formula period ν hν T hT u₀ F hF u hsol s, map_add, map_duhamel period A hA]
    congr 1
    exact hA _ _
  exact ordinary_mild_hasDerivAt period hp ν hν T hT (A (truncateOperator period q u₀))
    (mapPath period T A f) v hv t ht

/-- The actual derivative block of a field with enough total Sobolev regularity. -/
def availableWordBlock {q n : ℕ} (h : n + 2 ≤ q) (w : Fin n → Fin 4) :
    SobolevSpace period q →L[ℝ] SobolevSpace period 2 :=
  (wordBlock period 2 n w).comp (restrictOperator period (by omega : 2+n ≤ q))

/-- This available block is exactly the chosen derivative word as an L² field. -/
theorem availableWordBlock_value {q n : ℕ} (h : n + 2 ≤ q) (w : Fin n → Fin 4)
    (u : SobolevSpace period q) :
    value period (availableWordBlock period h w u) = word period u (by omega : n ≤ q) w := by
  change value period (wordBlock period 2 n w (restrictOperator period (by omega : 2+n ≤ q) u)) = _
  rw [wordBlock_value]
  rfl

/-- Actual derivative-word blocks commute with heat, including the endpoint at zero variance. -/
theorem availableWordBlock_heat {q n : ℕ} (h : n + 2 ≤ q) (w : Fin n → Fin 4)
    (v : ℝ≥0) (u : SobolevSpace period q) :
    availableWordBlock period h w (heatOperator period q v u) =
      heatOperator period 2 v (availableWordBlock period h w u) := by
  apply value_injective period
  rw [availableWordBlock_value, heatOperator_value, availableWordBlock_value]
  rfl

/-- Truncation preserves every derivative coordinate still within its range. -/
theorem word_truncate_coordinate {q n : ℕ} (hn : n ≤ q) (w : Fin n → Fin 4)
    (u : SobolevSpace period (q+1)) :
    word period (truncateOperator period q u) hn w = word period u (Nat.le_trans hn (Nat.le_succ q)) w := rfl

/-- Every finite derivative word below the source's Sobolev margin obeys the differentiated L² equation. -/
theorem viscous_mild_word_hasDerivAt {q n : ℕ} (h : n + 2 ≤ q) (w : Fin n → Fin 4)
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T) (u₀ : SobolevSpace period (q + 1))
    (F : Icc (0 : ℝ) T → SobolevSpace period (q + 1) → SobolevSpace period q)
    (hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period (q + 1) => F p.1 p.2))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q + 1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q + 1) (2 * ν * t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r
          (F (projIcc 0 T hT (t.val - r)) (u (projIcc 0 T hT (t.val - r)))))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => word period (extendPath T hT u r) (by omega : n ≤ q+1) w)
      (ν • laplacianEvaluation period 2 (by norm_num)
        (availableWordBlock period h w (truncateOperator period q (u ⟨t, ht.1.le, ht.2.le⟩))) +
        word period (F ⟨t, ht.1.le, ht.2.le⟩ (u ⟨t, ht.1.le, ht.2.le⟩)) (by omega : n ≤ q) w) t := by
  have hd := viscous_mild_block_hasDerivAt period (by norm_num : 2 ≤ 2)
    (availableWordBlock period h w) (availableWordBlock_heat period h w)
    ν hν T hT u₀ F hF u hsol t ht
  simpa only [availableWordBlock_value, word_truncate_coordinate] using hd

end EulerMildWordEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual highest derivative words preserve the gained-derivative heat mild formula. -/

noncomputable section

namespace EulerMildTopWord

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerVolterraConvolution EulerDuhamelDifferentiation
  EulerMildEquationBridge EulerMildWordEquation EulerSobolevWordBlocks
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The gained-kernel integral has exactly the ordinary Duhamel value after actual truncation. -/
theorem truncate_mild_integral {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : Icc (0 : ℝ) T) :
    truncateOperator period q
      (∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) =
      duhamel period ν T hT f t.val := by
  have h := truncate_heatConvolution period ν hν T hT f t
  rw [convolution_eq_interval T hT (heatKernel period q ν hν) (parabolicKernelBound ν)
    (heatKernel_joint_continuous period q ν hν) (parabolicKernelBound_integrable ν T hT)
    (fun r hr => parabolicKernelBound_nonneg ν r hr.1)
    (fun r hr y => heatKernel_bound period q ν hν r hr.1 y) f t] at h
  exact h

/-- An actual continuous H¹ path is the gained-kernel mild solution as soon as its genuine L² truncation obeys Duhamel. -/
theorem mild_of_truncated_formula (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period 1) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hsol : ∀ t : Icc (0 : ℝ) T, truncateOperator period 0 (u t) =
      heatFlow period 0 ν t.val (truncateOperator period 0 u₀) + duhamel period ν T hT f t.val) :
    ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period 1 (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period 0 ν hν r (extendPath T hT f (t.val-r)) := by
  intro t
  apply value_injective period
  have h := hsol t
  change truncateOperator period 0 (u t) = heatOperator period 0 (2*ν*t.val).toNNReal (truncateOperator period 0 u₀) + _ at h
  rw [← truncate_heatOperator, ← truncate_mild_integral period ν hν T hT f t, ← map_add] at h
  exact congrArg (fun x : SobolevSpace period 0 => value period x) h

/-- A genuine bounded derivative block with an arbitrary available Sobolev margin. -/
def boundedWordBlock (p n : ℕ) {q : ℕ} (h : p+n ≤ q) (w : Fin n → Fin 4) :
    SobolevSpace period q →L[ℝ] SobolevSpace period p :=
  (wordBlock period p n w).comp (restrictOperator period h)

/-- A bounded block has the exact underlying derivative word. -/
theorem boundedWordBlock_value (p n : ℕ) {q : ℕ} (h : p+n ≤ q) (w : Fin n → Fin 4)
    (u : SobolevSpace period q) :
    value period (boundedWordBlock period p n h w u) = word period u (by omega : n ≤ q) w := by
  change value period (wordBlock period p n w (restrictOperator period h u)) = _
  rw [wordBlock_value]
  rfl

/-- Every bounded actual word block commutes with the genuine heat semigroup. -/
theorem boundedWordBlock_heat (p n : ℕ) {q : ℕ} (h : p+n ≤ q) (w : Fin n → Fin 4)
    (v : ℝ≥0) (u : SobolevSpace period q) :
    boundedWordBlock period p n h w (heatOperator period q v u) =
      heatOperator period p v (boundedWordBlock period p n h w u) := by
  apply value_injective period
  rw [boundedWordBlock_value, heatOperator_value, boundedWordBlock_value]
  rfl

/-- Forgetting the last output derivative of a word block agrees with restricting the input. -/
theorem boundedWordBlock_truncate (q : ℕ) (w : Fin q → Fin 4) (u : SobolevSpace period (q+1)) :
    truncateOperator period 0 (boundedWordBlock period 1 q (by omega) w u) =
      boundedWordBlock period 0 q (by omega) w (truncateOperator period q u) := by
  apply value_injective period
  rw [value_truncateOperator, boundedWordBlock_value, boundedWordBlock_value]
  rfl

/-- The actual gained-derivative formula implies its ordinary lower-order form for a continuous source. -/
theorem truncated_formula {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r)))
    (t : Icc (0 : ℝ) T) :
    truncateOperator period q (u t) = heatFlow period q ν t.val (truncateOperator period q u₀) +
      duhamel period ν T hT f t.val := by
  rw [hsol t, map_add, truncate_heatOperator, truncate_mild_integral]
  rfl

/-- Actual highest derivative blocks satisfy the lower-order Duhamel identity. -/
theorem top_word_truncated {q : ℕ} (ν T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T, truncateOperator period q (u t) =
      heatFlow period q ν t.val (truncateOperator period q u₀) + duhamel period ν T hT f t.val)
    (w : Fin q → Fin 4) (t : Icc (0 : ℝ) T) :
    truncateOperator period 0 (boundedWordBlock period 1 q (by omega) w (u t)) =
      heatFlow period 0 ν t.val (truncateOperator period 0 (boundedWordBlock period 1 q (by omega) w u₀)) +
      duhamel period ν T hT (mapPath period T (boundedWordBlock period 0 q (by omega) w) f) t.val := by
  let B : SobolevSpace period q →L[ℝ] SobolevSpace period 0 := boundedWordBlock period 0 q (by omega) w
  have hh := congrArg B (hsol t)
  have hadd := map_add B (heatFlow period q ν t.val (truncateOperator period q u₀)) (duhamel period ν T hT f t.val)
  have hheat := boundedWordBlock_heat period 0 q (by omega) w (2*ν*t.val).toNNReal (truncateOperator period q u₀)
  have hduh := map_duhamel period B (boundedWordBlock_heat period 0 q (by omega) w) ν T hT f t.val
  rw [hadd, hduh] at hh
  change B (truncateOperator period q (u t)) = B (heatOperator period q (2*ν*t.val).toNNReal (truncateOperator period q u₀)) + _ at hh
  rw [hheat] at hh
  rw [boundedWordBlock_truncate, boundedWordBlock_truncate]
  exact hh

/-- Every highest-order derivative word of an actual H^(q+1) mild solution is itself an actual H¹ mild solution with its differentiated L² source. -/
theorem top_word_mild {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r)))
    (w : Fin q → Fin 4) :
    ∀ t : Icc (0 : ℝ) T,
      boundedWordBlock period 1 q (by omega) w (u t) =
        heatOperator period 1 (2*ν*t.val).toNNReal (boundedWordBlock period 1 q (by omega) w u₀) +
        ∫ r in (0 : ℝ)..t.val, heatKernel period 0 ν hν r
          (extendPath T hT (mapPath period T (boundedWordBlock period 0 q (by omega) w) f) (t.val-r)) := by
  exact mild_of_truncated_formula period ν hν T hT
    (boundedWordBlock period 1 q (by omega) w u₀)
    (mapPath period T (boundedWordBlock period 0 q (by omega) w) f)
    (mapPath period T (boundedWordBlock period 1 q (by omega) w) u)
    (top_word_truncated period ν T hT u₀ f u (truncated_formula period ν hν T hT u₀ f u hsol) w)

end EulerMildTopWord
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact restart identities for the genuine cylinder heat and Bochner Duhamel integrals. -/

noncomputable section

namespace EulerHeatRestart

open MeasureTheory Set EulerCylinderSobolevSpace EulerSobolevHeat EulerSobolevHeatGenerator
  EulerDuhamelDifferentiation EulerVolterraConvolution
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Actual viscous heat obeys the semigroup law at nonnegative physical times. -/
theorem heatFlow_semigroup {q : ℕ} (ν : ℝ) (hν : 0 ≤ ν) (s t : ℝ) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (u : SobolevSpace period q) :
    heatFlow period q ν s (heatFlow period q ν t u) = heatFlow period q ν (s+t) u := by
  unfold heatFlow
  rw [heatOperator_semigroup]
  apply congrArg (fun v : ℝ≥0 => heatOperator period q v u)
  rw [mul_add, Real.toNNReal_add (by positivity : 0 ≤ 2*ν*s) (by positivity : 0 ≤ 2*ν*t)]


/-- Heat propagates the earlier Duhamel history exactly to a later time. -/
theorem heatFlow_duhamel_history {q : ℕ} (ν : ℝ) (hν : 0 ≤ ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) :
    heatFlow period q ν (t-a) (duhamel period ν T hT f a) =
      ∫ s in (0 : ℝ)..a, heatFlow period q ν (t-s) (extendPath T hT f s) := by
  unfold duhamel
  rw [← (heatFlow period q ν (t-a)).intervalIntegral_comp_comm
    ((shiftedHeat_continuous period ν T hT f a).intervalIntegrable 0 a)]
  apply intervalIntegral.integral_congr_ae
  filter_upwards [] with s hs
  rw [uIoc_of_le ha] at hs
  have hh := heatFlow_semigroup period ν hν (t-a) (a-s) (sub_nonneg.mpr hat) (sub_nonneg.mpr hs.2)
    (extendPath T hT f s)
  simpa only [sub_add_sub_cancel] using hh

/-- The actual Bochner Duhamel integral splits into propagated history and forcing after the restart time. -/
theorem duhamel_restart {q : ℕ} (ν : ℝ) (hν : 0 ≤ ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) :
    duhamel period ν T hT f t = heatFlow period q ν (t-a) (duhamel period ν T hT f a) +
      ∫ s in a..t, heatFlow period q ν (t-s) (extendPath T hT f s) := by
  rw [heatFlow_duhamel_history period ν hν T hT f a t ha hat]
  exact (intervalIntegral.integral_add_adjacent_intervals
    ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable (μ := volume) 0 a)
    ((shiftedHeat_continuous period ν T hT f t).intervalIntegrable (μ := volume) a t)).symm

/-- The full genuine inhomogeneous heat solution restarts from its attained state. -/
theorem inhomogeneous_heat_restart {q : ℕ} (ν : ℝ) (hν : 0 ≤ ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (u₀ : SobolevSpace period q)
    (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) :
    heatFlow period q ν t u₀ + duhamel period ν T hT f t =
      heatFlow period q ν (t-a) (heatFlow period q ν a u₀ + duhamel period ν T hT f a) +
        ∫ s in a..t, heatFlow period q ν (t-s) (extendPath T hT f s) := by
  rw [map_add, heatFlow_semigroup period ν hν (t-a) a (sub_nonneg.mpr hat) ha,
    sub_add_cancel, duhamel_restart period ν hν T hT f a t ha hat, add_assoc]

/-- The old-history and new-source identity written in elapsed time after the restart. -/
theorem duhamel_restart_shifted {q : ℕ} (ν : ℝ) (hν : 0 ≤ ν) (T : ℝ) (hT : 0 ≤ T)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) (a t : ℝ) (ha : 0 ≤ a) (ht : 0 ≤ t) :
    duhamel period ν T hT f (a+t) = heatFlow period q ν t (duhamel period ν T hT f a) +
      ∫ r in (0 : ℝ)..t, heatFlow period q ν (t-r) (extendPath T hT f (a+r)) := by
  have hh := duhamel_restart period ν hν T hT f a (a+t) ha (by linarith)
  rw [add_sub_cancel_left] at hh
  rw [hh]
  congr 1
  have hi := intervalIntegral.integral_comp_add_left
    (fun s => heatFlow period q ν (a+t-s) (extendPath T hT f s)) a (a := 0) (b := t)
  simp only [add_zero] at hi
  have he : (fun r => heatFlow period q ν (a+t-(a+r)) (extendPath T hT f (a+r))) =
      fun r => heatFlow period q ν (t-r) (extendPath T hT f (a+r)) := by
    funext r
    congr 2
    ring
  rw [he] at hi
  exact hi.symm

end EulerHeatRestart
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine heat regularization of continuous Sobolev paths, uniformly in time. -/

noncomputable section

namespace EulerHeatRegularizedPaths

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerGaussianCylinderHeat EulerMildWordEquation
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A concrete three-derivative heat regularizer on the actual Sobolev scale. -/
def heatRegularizer (q n : ℕ) : SobolevSpace period q →L[ℝ] SobolevSpace period (q+3) :=
  heatGainThree period q (smoothingVariance n) (smoothingVariance_pos n)

/-- The total actual Gaussian variance of the regularizer. -/
def regularizerVariance (n : ℕ) : ℝ≥0 := smoothingVariance n + (smoothingVariance n + smoothingVariance n)

/-- The total regularizing variance tends to zero. -/
theorem regularizerVariance_tendsto : Filter.Tendsto regularizerVariance Filter.atTop (𝓝 0) := by
  change Filter.Tendsto (fun n => smoothingVariance n + (smoothingVariance n + smoothingVariance n)) Filter.atTop (𝓝 0)
  simpa only [add_zero] using
    smoothingVariance_tendsto.add (smoothingVariance_tendsto.add smoothingVariance_tendsto)

/-- The regularizer has exactly its stated genuine L² heat value. -/
theorem heatRegularizer_value {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    value period (heatRegularizer period q n u) = cylinderHeat period (regularizerVariance n) (value period u) :=
  heatGainThree_value period _ _ u

/-- Forgetting the three extra derivatives gives the actual contractive heat evolution. -/
theorem restrict_heatRegularizer {q : ℕ} (n : ℕ) (u : SobolevSpace period q) :
    restrictOperator period (by omega : q ≤ q+3) (heatRegularizer period q n u) =
      heatOperator period q (regularizerVariance n) u :=
  restrict_heatGainThree period _ _ u

/-- The genuine regularizer commutes with actual heat. -/
theorem heatRegularizer_heat {q : ℕ} (n : ℕ) (v : ℝ≥0) (u : SobolevSpace period q) :
    heatRegularizer period q n (heatOperator period q v u) =
      heatOperator period (q+3) v (heatRegularizer period q n u) := by
  apply value_injective period
  rw [heatRegularizer_value, heatOperator_value, heatOperator_value, heatRegularizer_value,
    cylinderHeat_semigroup, cylinderHeat_semigroup, add_comm]

/-- Heat acting pointwise on a continuous Sobolev time path. -/
def pathHeat (q : ℕ) (T : ℝ) (v : ℝ≥0) (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    C(Icc (0 : ℝ) T, SobolevSpace period q) := mapPath period T (heatOperator period q v) u

/-- Strong heat continuity is uniform over every compact continuous time path. -/
theorem pathHeat_continuous {q : ℕ} (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    Continuous (fun v : ℝ≥0 => pathHeat period q T v u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact Continuous.comp
    (g := fun p : ℝ≥0 × SobolevSpace period q => heatOperator period q p.1 p.2)
    (f := fun p : ℝ≥0 × Icc (0 : ℝ) T => (p.1, u p.2))
    (heatOperator_joint_continuous period q) (continuous_fst.prodMk (u.continuous.comp continuous_snd))

/-- A continuous path regularized by three genuine spatial heat derivatives. -/
def regularizedPath {q : ℕ} (T : ℝ) (n : ℕ) (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    C(Icc (0 : ℝ) T, SobolevSpace period (q+3)) := mapPath period T (heatRegularizer period q n) u

/-- Regularized paths converge uniformly in their original complete Sobolev norm. -/
theorem regularizedPath_tendsto {q : ℕ} (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    Filter.Tendsto (fun n => mapPath period T (restrictOperator period (by omega : q ≤ q+3))
      (regularizedPath period T n u)) Filter.atTop (𝓝 u) := by
  have h := (pathHeat_continuous period T u).continuousAt.tendsto.comp regularizerVariance_tendsto
  have hzero : pathHeat period q T 0 u = u := by
    apply ContinuousMap.ext
    intro t
    exact heatOperator_zero period (u t)
  rw [hzero] at h
  convert h using 1
  funext n
  apply ContinuousMap.ext
  intro t
  exact restrict_heatRegularizer period n (u t)

/-- Regularization at adjacent Sobolev levels has exactly the same underlying field. -/
theorem heatRegularizer_truncate {q : ℕ} (n : ℕ) (u : SobolevSpace period (q+1)) :
    heatRegularizer period q n (truncateOperator period q u) =
      restrictOperator period (by omega : q+3 ≤ q+1+3) (heatRegularizer period (q+1) n u) := by
  apply value_injective period
  rw [heatRegularizer_value, value_truncateOperator, value_restrictOperator, heatRegularizer_value]

end EulerHeatRegularizedPaths
end
end EulerChunkUnit

section EulerChunkUnit

/-! The genuine commuting coordinate derivatives and bounded Laplacian on the complete Sobolev scale. -/

noncomputable section

namespace EulerSobolevLaplacian

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerMetricTransport
  EulerCylinderSobolev EulerCylinderSobolevSpace EulerSobolevHeat EulerSobolevHeatGenerator
  EulerMollifierRepresentative EulerPressureSpatialRegularity EulerSpatialSobolevInverse EulerTransportDerivatives
open scoped Topology ContDiff ENNReal NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- A genuine Sobolev coordinate derivative agrees with every smooth representative's classical derivative. -/
theorem derivative_value_ae {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q+1))
    (g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    (value period (derivativeOperator period q i u) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      fieldDerivative period (standardDirection i) g :=
  EulerStrongSmoothJet.translation_derivative_ae period (standardDirection i)
    (value period u) (value period (derivativeOperator period q i u)) g hu hg
    (derivativeOperator_hasDerivAt period i u)

/-- Coordinate derivatives commute on every genuinely smooth represented Sobolev field. -/
theorem derivative_commute_smooth {q : ℕ} (i j : Fin 4) (u : SobolevSpace period (q+2))
    (g : LiftDomain period → Vector3)
    (hu : (value period u : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    derivativeOperator period q i (derivativeOperator period (q+1) j u) =
      derivativeOperator period q j (derivativeOperator period (q+1) i u) := by
  apply value_injective period
  apply Lp.ext
  have hi := derivative_value_ae period i (derivativeOperator period (q+1) j u)
    (fieldDerivative period (standardDirection j) g) (derivative_value_ae period j u g hu hg)
    (fieldDerivative_smooth period (standardDirection j) g hg)
  have hj := derivative_value_ae period j (derivativeOperator period (q+1) i u)
    (fieldDerivative period (standardDirection i) g) (derivative_value_ae period i u g hu hg)
    (fieldDerivative_smooth period (standardDirection i) g hg)
  filter_upwards [hi, hj] with x hix hjx
  rw [hix, hjx]
  exact EulerLiftedCurl.fieldDerivatives_commute period (standardDirection i) (standardDirection j) g hg x

/-- Strong coordinate derivatives commute for every actual finite Sobolev field, by genuine smooth density. -/
theorem derivative_commute {q : ℕ} (i j : Fin 4) (u : SobolevSpace period (q+2)) :
    derivativeOperator period q i (derivativeOperator period (q+1) j u) =
      derivativeOperator period q j (derivativeOperator period (q+1) i u) := by
  let A := (derivativeOperator period q i).comp (derivativeOperator period (q+1) j)
  let B := (derivativeOperator period q j).comp (derivativeOperator period (q+1) i)
  have hA := A.continuous.continuousAt.tendsto.comp (sobolevMollifier_tendsto period u)
  have hB := B.continuous.continuousAt.tendsto.comp (sobolevMollifier_tendsto period u)
  have he : (fun n => A (sobolevMollifier period (q+2) n u)) =
      fun n => B (sobolevMollifier period (q+2) n u) := by
    funext n
    exact derivative_commute_smooth period i j (sobolevMollifier period (q+2) n u)
      (smoothMollifier period n (value period u)) (sobolevMollifier_representative period n u)
      (smoothMollifier_smooth period n (value period u))
  change Filter.Tendsto (fun n => A (sobolevMollifier period (q+2) n u)) Filter.atTop (𝓝 (A u)) at hA
  rw [he] at hA
  exact tendsto_nhds_unique hA hB

/-- The actual Laplacian as a bounded map H^(q+2)→Hq. -/
def laplacianOperator (q : ℕ) : SobolevSpace period (q+2) →L[ℝ] SobolevSpace period q :=
  ∑ i : Fin 4, (derivativeOperator period q i).comp (derivativeOperator period (q+1) i)

/-- The bounded Laplacian is the sum of the genuine pure second derivatives. -/
theorem laplacianOperator_apply {q : ℕ} (u : SobolevSpace period (q+2)) :
    laplacianOperator period q u = ∑ i : Fin 4,
      derivativeOperator period q i (derivativeOperator period (q+1) i u) := by
  simp only [laplacianOperator, sum_apply, ContinuousLinearMap.comp_apply]

/-- Its L² field is exactly the previously proved actual Laplacian evaluation. -/
theorem laplacianOperator_value {q : ℕ} (u : SobolevSpace period (q+2)) :
    value period (laplacianOperator period q u) = laplacianEvaluation period (q+2) (by omega) u := by
  rw [laplacianOperator_apply, laplacianEvaluation_apply]
  change (valueOperator period q) (∑ i : Fin 4, _) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change u.val ⟨⟨2, _⟩, Fin.snoc (Fin.snoc Fin.elim0 i) i⟩ = u.val ⟨⟨2, _⟩, fun _ => i⟩
  have hw : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin 4) i) i = (fun _ : Fin 2 => i) := by
    funext j
    fin_cases j <;> rfl
  rw [hw]

/-- The actual complete-Sobolev Laplacian has norm at most four. -/
theorem laplacianOperator_bound {q : ℕ} (u : SobolevSpace period (q+2)) :
    ‖laplacianOperator period q u‖ ≤ 4 * ‖u‖ := by
  rw [laplacianOperator_apply]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : Fin 4, ‖u‖ := Finset.sum_le_sum fun i _ =>
      (derivativeOperator_bound period i _).trans (derivativeOperator_bound period i u)
    _ = _ := by simp

/-- The actual Laplacian commutes with every coordinate derivative. -/
theorem laplacian_derivative {q : ℕ} (i : Fin 4) (u : SobolevSpace period (q+3)) :
    laplacianOperator period q (derivativeOperator period (q+2) i u) =
      derivativeOperator period q i (laplacianOperator period (q+1) u) := by
  rw [laplacianOperator_apply, laplacianOperator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [derivative_commute period j i u,
    derivative_commute period j i (derivativeOperator period (q+2) j u)]

end EulerSobolevLaplacian
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact heat commutation with the genuine Sobolev derivatives and Laplacian. -/

noncomputable section

namespace EulerSobolevLaplacian

open EulerCylinderSobolevSpace EulerSobolevHeat
open scoped NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- Actual heat commutes with every strong coordinate derivative between consecutive Sobolev levels. -/
theorem derivative_heat {q : ℕ} (i : Fin 4) (v : ℝ≥0) (u : SobolevSpace period (q+1)) :
    derivativeOperator period q i (heatOperator period (q+1) v u) =
      heatOperator period q v (derivativeOperator period q i u) := by
  apply Subtype.ext
  funext w
  rfl

/-- Actual heat commutes with the genuine Laplacian between Sobolev levels. -/
theorem laplacian_heat {q : ℕ} (v : ℝ≥0) (u : SobolevSpace period (q+2)) :
    laplacianOperator period q (heatOperator period (q+2) v u) =
      heatOperator period q v (laplacianOperator period q u) := by
  rw [laplacianOperator_apply, laplacianOperator_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_heat, derivative_heat]

end EulerSobolevLaplacian
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine heat regularizations of the constructed mild solution satisfy the differentiated heat equation. -/

noncomputable section

namespace EulerRegularizedMildEquation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerSobolevLaplacian EulerHeatRegularizedPaths
  EulerMildWordEquation EulerVolterraConvolution
open scoped Topology NNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The actual three-derivative heat regularization of an H¹ mild state. -/
def regularizedState (T : ℝ) (n : ℕ) (u : C(Icc (0 : ℝ) T, SobolevSpace period 1)) :
    C(Icc (0 : ℝ) T, SobolevSpace period 3) :=
  mapPath period T ((heatRegularizer period 0 n).comp (truncateOperator period 0)) u

/-- The same genuine heat regularization of the source, retained at the gradient-energy source order. -/
def regularizedForcing (T : ℝ) (n : ℕ) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0)) :
    C(Icc (0 : ℝ) T, SobolevSpace period 1) :=
  mapPath period T ((restrictOperator period (by norm_num : 1 ≤ 3)).comp (heatRegularizer period 0 n)) f

/-- The original-order restriction of the regularized state is exactly the actual H¹ heat path. -/
theorem regularizedState_low_eq (T : ℝ) (n : ℕ) (u : C(Icc (0 : ℝ) T, SobolevSpace period 1)) :
    (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (regularizedState period T n u) = pathHeat period 1 T (regularizerVariance n) u := by
  apply ContinuousMap.ext
  intro t
  apply value_injective period
  change value period (restrictOperator period (by norm_num : 1 ≤ 3)
    (heatRegularizer period 0 n (truncateOperator period 0 (u t)))) =
      value period (heatOperator period 1 (regularizerVariance n) (u t))
  rw [value_restrictOperator, heatRegularizer_value, value_truncateOperator, heatOperator_value]

/-- The regularized state converges uniformly in its original actual H¹ topology. -/
theorem regularizedState_low_tendsto (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period 1)) :
    Filter.Tendsto (fun n => (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (regularizedState period T n u)) Filter.atTop (𝓝 u) := by
  have h := (pathHeat_continuous period T u).continuousAt.tendsto.comp regularizerVariance_tendsto
  have hzero : pathHeat period 1 T 0 u = u := by
    apply ContinuousMap.ext
    intro t
    exact heatOperator_zero period (u t)
  rw [hzero] at h
  simpa only [regularizedState_low_eq, Function.comp_def] using h

/-- The source's actual L² value is regularized by the same genuine heat operator. -/
theorem regularizedForcing_value_eq (T : ℝ) (n : ℕ) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0)) :
    (valueOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T) (regularizedForcing period T n f) =
      (valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)
        (pathHeat period 0 T (regularizerVariance n) f) := by
  apply ContinuousMap.ext
  intro t
  change value period (restrictOperator period (by norm_num : 1 ≤ 3) (heatRegularizer period 0 n (f t))) =
    value period (heatOperator period 0 (regularizerVariance n) (f t))
  rw [value_restrictOperator, heatRegularizer_value, heatOperator_value]

/-- The regularized forcing converges uniformly in actual L², with no source derivative premise. -/
theorem regularizedForcing_value_tendsto (T : ℝ) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0)) :
    Filter.Tendsto (fun n => (valueOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (regularizedForcing period T n f)) Filter.atTop
      (𝓝 ((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T) f)) := by
  have h := (pathHeat_continuous period T f).continuousAt.tendsto.comp regularizerVariance_tendsto
  have hzero : pathHeat period 0 T 0 f = f := by
    apply ContinuousMap.ext
    intro t
    exact heatOperator_zero period (f t)
  rw [hzero] at h
  have hv := ((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)).continuous.continuousAt.tendsto.comp h
  simpa only [regularizedForcing_value_eq, Function.comp_def] using hv

/-- The first derivative of the genuine regularizer, as a bounded heat-commuting block. -/
def regularizerFirst (n : ℕ) (i : Fin 4) : SobolevSpace period 0 →L[ℝ] SobolevSpace period 2 :=
  (derivativeOperator period 2 i).comp (heatRegularizer period 0 n)

/-- The regularized first-derivative block commutes with actual heat. -/
theorem regularizerFirst_heat (n : ℕ) (i : Fin 4) (v : ℝ≥0) (x : SobolevSpace period 0) :
    regularizerFirst period n i (heatOperator period 0 v x) =
      heatOperator period 2 v (regularizerFirst period n i x) := by
  change derivativeOperator period 2 i (heatRegularizer period 0 n (heatOperator period 0 v x)) = _
  rw [heatRegularizer_heat, derivative_heat]
  rfl

/-- The regularized first derivative has the exact commuting Laplacian value. -/
theorem regularizerFirst_laplacian (n : ℕ) (i : Fin 4) (x : SobolevSpace period 0) :
    laplacianEvaluation period 2 (by norm_num) (regularizerFirst period n i x) =
      value period (derivativeOperator period 0 i (laplacianOperator period 1 (heatRegularizer period 0 n x))) := by
  rw [← laplacianOperator_value]
  exact congrArg (value period) (laplacian_derivative period i (heatRegularizer period 0 n x))

/-- Restriction preserves the source's regularized first derivative exactly. -/
theorem regularizerFirst_source (n : ℕ) (i : Fin 4) (x : SobolevSpace period 0) :
    value period (regularizerFirst period n i x) =
      value period (derivativeOperator period 0 i
        (restrictOperator period (by norm_num : 1 ≤ 3) (heatRegularizer period 0 n x))) := rfl

/-- Actual derivative evaluation is linear in a scaled sum. -/
theorem value_derivative_smul_add (i : Fin 4) (ν : ℝ) (a b : SobolevSpace period 1) :
    value period (derivativeOperator period 0 i (ν • a+b)) =
      ν • value period (derivativeOperator period 0 i a) + value period (derivativeOperator period 0 i b) := by
  let L := (valueOperator period 0).comp (derivativeOperator period 0 i)
  change L (ν • a+b) = ν • L a + L b
  rw [map_add, map_smul]

/-- The exact algebraic form of the regularized first-word heat right-hand side. -/
theorem regularizerFirst_rhs (n : ℕ) (i : Fin 4) (ν : ℝ)
    (u : SobolevSpace period 1) (f : SobolevSpace period 0) :
    ν • laplacianEvaluation period 2 (by norm_num) (regularizerFirst period n i (truncateOperator period 0 u)) +
      value period (regularizerFirst period n i f) =
      value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (heatRegularizer period 0 n (truncateOperator period 0 u)) +
          restrictOperator period (by norm_num : 1 ≤ 3) (heatRegularizer period 0 n f))) := by
  rw [regularizerFirst_laplacian period n i (truncateOperator period 0 u),
    regularizerFirst_source period n i f]
  exact (value_derivative_smul_add period i ν _ _).symm

/-- Every genuine spatial heat regularization of the actual mild solution satisfies the first-word heat equation used in maximal regularity. -/
theorem regularizedState_first_time_derivative (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u₀ : SobolevSpace period 1) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period 1 (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period 0 ν hν r (extendPath T hT f (t.val-r)))
    (n : ℕ) (t : ℝ) (ht : t ∈ Ioo 0 T) (i : Fin 4) :
    HasDerivAt (fun s => value period (derivativeOperator period 2 i
      (extendPath T hT (regularizedState period T n u) s)))
      (value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT (regularizedState period T n u) t) +
          extendPath T hT (regularizedForcing period T n f) t))) t := by
  have hF : Continuous (fun p : Icc (0 : ℝ) T × SobolevSpace period 1 => f p.1) :=
    f.continuous.comp continuous_fst
  have hd := viscous_mild_block_hasDerivAt period (by norm_num : 2 ≤ 2)
    (regularizerFirst period n i) (regularizerFirst_heat period n i) ν hν T hT u₀
    (fun t _ => f t) hF u hsol t ht
  have hd' := hd.congr_deriv (regularizerFirst_rhs period n i ν (u ⟨t, ht.1.le, ht.2.le⟩) (f ⟨t, ht.1.le, ht.2.le⟩))
  change HasDerivAt _ (value period (derivativeOperator period 0 i
    (ν • laplacianOperator period 1 (heatRegularizer period 0 n (truncateOperator period 0 (u (projIcc 0 T hT t)))) +
      restrictOperator period (by norm_num : 1 ≤ 3) (heatRegularizer period 0 n (f (projIcc 0 T hT t)))))) t
  rw [projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩]
  exact hd'

end EulerRegularizedMildEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact derivative coordinates of genuine Sobolev word blocks. -/

noncomputable section

namespace EulerSobolevWordBlocks

open EulerLiftedGradientSpace EulerCylinderSobolevSpace

variable (period : ℝ) [Fact (0 < period)]

/-- Every derivative coordinate of a true word block is the corresponding concatenated original word. -/
theorem wordBlock_word (q n : ℕ) (w : Fin n → Fin 4) (u : SobolevSpace period (q+n))
    {m : ℕ} (hm : m ≤ q) (v : Fin m → Fin 4) :
    word period (wordBlock period q n w u) hm v =
      word period u (by omega : m+n ≤ q+n) (Fin.append v w) := by
  induction n with
  | zero =>
    have hw : w = Fin.elim0 := Subsingleton.elim _ _
    subst w
    have he : Fin.append v (Fin.elim0 : Fin 0 → Fin 4) = v := by
      funext i
      exact Fin.append_left v Fin.elim0 i
    rw [he]
    rfl
  | succ n ih =>
    change word period (wordBlock period q n (Fin.init w)
      (derivativeOperator period (q+n) (w (Fin.last n)) u)) hm v = _
    rw [ih]
    change u.val ⟨⟨m+n+1, _⟩, Fin.snoc (Fin.append v (Fin.init w)) (w (Fin.last n))⟩ = _
    rw [← Fin.append_snoc, Fin.snoc_init_self]
    rfl

end EulerSobolevWordBlocks
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual higher Sobolev norms controlled by lower norms and finitely many top derivative blocks. -/

noncomputable section

namespace EulerSobolevTopBlocks

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevWordBlocks

variable (period : ℝ) [Fact (0 < period)]

/-- A full top derivative is literally a second derivative of one of the genuine top word blocks. -/
theorem top_word_block (q : ℕ) (u : SobolevSpace period (2+q)) (w : Fin (2+q) → Fin 4) :
    word period u (le_refl (2+q)) w =
      word period (wordBlock period 2 q (fun i => w (Fin.natAdd 2 i)) u) (le_refl 2)
        (fun i => w (Fin.castAdd q i)) := by
  rw [wordBlock_word, Fin.append_castAdd_natAdd]

/-- The genuine complete H^(q+2) norm is controlled by H^(q+1) and all order-q H² derivative blocks. -/
theorem top_blocks_norm_sq (q : ℕ) (u : SobolevSpace period (2+q)) :
    ‖u‖^2 ≤ ‖restrictOperator period (by omega : 1+q ≤ 2+q) u‖^2 +
      ∑ w : Fin q → Fin 4, ‖wordBlock period 2 q w u‖^2 := by
  have hsum : 0 ≤ ∑ w : Fin q → Fin 4, ‖wordBlock period 2 q w u‖^2 :=
    Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hB : 0 ≤ ‖restrictOperator period (by omega : 1+q ≤ 2+q) u‖^2 +
      ∑ w : Fin q → Fin 4, ‖wordBlock period 2 q w u‖^2 := add_nonneg (sq_nonneg _) hsum
  apply (Real.le_sqrt (norm_nonneg u) hB).mp
  change ‖u.val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  rintro ⟨⟨n, hn⟩, w⟩
  apply Real.le_sqrt_of_sq_le
  by_cases hlow : n ≤ 1+q
  · have hnorm : ‖u.val ⟨⟨n, hn⟩, w⟩‖ ≤ ‖restrictOperator period (by omega : 1+q ≤ 2+q) u‖ :=
      word_norm_le period (restrictOperator period (by omega : 1+q ≤ 2+q) u)
        ⟨⟨n, Nat.lt_succ_of_le hlow⟩, w⟩
    nlinarith [norm_nonneg (u.val ⟨⟨n, hn⟩, w⟩), norm_nonneg (restrictOperator period (by omega : 1+q ≤ 2+q) u)]
  · have hn2 : n = 2+q := by omega
    subst n
    have hw := top_word_block period q u w
    change ‖word period u (le_refl (2+q)) w‖^2 ≤ _
    rw [hw]
    have hnorm := word_norm_le period (wordBlock period 2 q (fun i => w (Fin.natAdd 2 i)) u)
      (⟨⟨2, by omega⟩, fun i => w (Fin.castAdd q i)⟩ : SobolevWord 2)
    change ‖word period (wordBlock period 2 q (fun i => w (Fin.natAdd 2 i)) u)
      (le_refl 2) (fun i => w (Fin.castAdd q i))‖ ≤ _ at hnorm
    have hs := Finset.single_le_sum (fun v _ => sq_nonneg ‖wordBlock period 2 q v u‖)
      (Finset.mem_univ (fun i => w (Fin.natAdd 2 i)))
    nlinarith [norm_nonneg (word period (wordBlock period 2 q (fun i => w (Fin.natAdd 2 i)) u)
      (le_refl 2) (fun i => w (Fin.castAdd q i))),
      norm_nonneg (wordBlock period 2 q (fun i => w (Fin.natAdd 2 i)) u),
      sq_nonneg ‖restrictOperator period (by omega : 1+q ≤ 2+q) u‖]

end EulerSobolevTopBlocks
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact compatibility of the actual heat regularizations with highest derivative blocks. -/

noncomputable section

namespace EulerRegularizedTopBlocks

open Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerGaussianCylinderHeat EulerHeatRegularizedPaths EulerMildWordEquation
  EulerMildTopWord EulerRegularizedMildEquation EulerSobolevWordBlocks
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Every preexisting derivative word of a genuine heat regularizer is regularized by the same L² heat operator. -/
theorem heatRegularizer_word {q m : ℕ} (n : ℕ) (hm : m ≤ q) (w : Fin m → Fin 4)
    (u : SobolevSpace period q) :
    word period (heatRegularizer period q n u) (by omega : m ≤ q+3) w =
      cylinderHeat period (regularizerVariance n) (word period u hm w) := by
  have h := congrArg (fun v : SobolevSpace period q => word period v hm w)
    (restrict_heatRegularizer period n u)
  exact h

/-- The actual regularized state, retained at the full maximal-regularity spatial order. -/
def maximalApproximation (q : ℕ) (T : ℝ) (n : ℕ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    C(Icc (0 : ℝ) T, SobolevSpace period (2+q)) :=
  mapPath period T ((restrictOperator period (by omega : 2+q ≤ q+3)).comp
    ((heatRegularizer period q n).comp (truncateOperator period q))) u

/-- Restricting the maximal-regularity approximation is the genuine original-order heat path. -/
theorem maximalApproximation_low (q : ℕ) (T : ℝ) (n : ℕ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    (restrictOperator period (by omega : q+1 ≤ 2+q)).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (maximalApproximation period q T n u) = pathHeat period (q+1) T (regularizerVariance n) u := by
  apply ContinuousMap.ext
  intro t
  apply value_injective period
  change value period (restrictOperator period (by omega : q+1 ≤ 2+q)
    (restrictOperator period (by omega : 2+q ≤ q+3) (heatRegularizer period q n (truncateOperator period q (u t))))) =
      value period (heatOperator period (q+1) (regularizerVariance n) (u t))
  rw [value_restrictOperator, value_restrictOperator, heatRegularizer_value, value_truncateOperator, heatOperator_value]

/-- The full approximation converges uniformly in the original actual Sobolev topology. -/
theorem maximalApproximation_low_tendsto (q : ℕ) (T : ℝ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    Filter.Tendsto (fun n => (restrictOperator period (by omega : q+1 ≤ 2+q)).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (maximalApproximation period q T n u)) Filter.atTop (𝓝 u) := by
  have h := (pathHeat_continuous period T u).continuousAt.tendsto.comp regularizerVariance_tendsto
  have hzero : pathHeat period (q+1) T 0 u = u := by
    apply ContinuousMap.ext
    intro t
    exact heatOperator_zero period (u t)
  rw [hzero] at h
  simpa only [maximalApproximation_low, Function.comp_def] using h

/-- Every top derivative block of the full approximation is exactly the corresponding H² approximation of the actual H¹ word solution. -/
theorem maximalApproximation_word (q : ℕ) (T : ℝ) (n : ℕ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (w : Fin q → Fin 4) :
    (wordBlock period 2 q w).compLeftContinuous ℝ (Icc (0 : ℝ) T) (maximalApproximation period q T n u) =
      (truncateOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T)
        (regularizedState period T n (mapPath period T (boundedWordBlock period 1 q (by omega) w) u)) := by
  apply ContinuousMap.ext
  intro t
  apply value_injective period
  change value period (wordBlock period 2 q w
    (restrictOperator period (by omega : 2+q ≤ q+3) (heatRegularizer period q n (truncateOperator period q (u t))))) =
      value period (truncateOperator period 2 (heatRegularizer period 0 n
        (truncateOperator period 0 (boundedWordBlock period 1 q (by omega) w (u t)))))
  rw [wordBlock_value, value_truncateOperator, heatRegularizer_value, value_truncateOperator,
    boundedWordBlock_value]
  exact heatRegularizer_word period n (le_refl q) w (truncateOperator period q (u t))

end EulerRegularizedTopBlocks
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual lifted gradient and divergence constraints persist under every available strong derivative word. -/

noncomputable section

namespace EulerSobolevWordConstraints

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevWordBlocks EulerDivergenceFreeHeat

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine orthogonal lifted gradient projection acting on the complete Sobolev scale. -/
def sobolevGradientProjection (q : ℕ) (κ : ℝ) (m : Vector3) :
    SobolevSpace period q →L[ℝ] SobolevSpace period q :=
  liftOperator period q (gradientProjection period κ m)
    (fun a f => (gradientProjection_translation period κ m a f).symm)

/-- Its zeroth coordinate is exactly the original L² orthogonal projection. -/
theorem sobolevGradientProjection_value {q : ℕ} (κ : ℝ) (m : Vector3) (u : SobolevSpace period q) :
    value period (sobolevGradientProjection period q κ m u) = gradientProjection period κ m (value period u) := rfl

/-- The actual Sobolev gradient projection acts on each genuine derivative coordinate. -/
theorem sobolevGradientProjection_word {q n : ℕ} (hn : n ≤ q) (κ : ℝ) (m : Vector3)
    (u : SobolevSpace period q) (w : Fin n → Fin 4) :
    word period (sobolevGradientProjection period q κ m u) hn w =
      gradientProjection period κ m (word period u hn w) := rfl

/-- A divergence-free Sobolev field has zero Sobolev gradient projection, including all derivatives. -/
theorem sobolevGradientProjection_zero {q : ℕ} (κ : ℝ) (m : Vector3) (u : SobolevSpace period q)
    (hu : value period u ∈ divergenceFreeSpace period κ m) :
    sobolevGradientProjection period q κ m u = 0 := by
  apply value_injective period
  rw [sobolevGradientProjection_value]
  exact (gradientEvaluation_zero_iff period κ m u).mpr hu

/-- Every actual derivative word of a divergence-free field remains divergence-free. -/
theorem word_divergenceFree {q n : ℕ} (hn : n ≤ q) (κ : ℝ) (m : Vector3)
    (u : SobolevSpace period q) (hu : value period u ∈ divergenceFreeSpace period κ m)
    (w : Fin n → Fin 4) : word period u hn w ∈ divergenceFreeSpace period κ m := by
  apply (gradientSpace period κ m).orthogonalProjectionOnto_eq_zero_iff.mp
  apply Subtype.ext
  change gradientProjection period κ m (word period u hn w) = 0
  rw [← sobolevGradientProjection_word period hn κ m u w,
    sobolevGradientProjection_zero period κ m u hu]
  rfl

/-- A genuine gradient field is fixed by the Sobolev gradient projection. -/
theorem sobolevGradientProjection_self {q : ℕ} (κ : ℝ) (m : Vector3) (u : SobolevSpace period q)
    (hu : value period u ∈ gradientSpace period κ m) :
    sobolevGradientProjection period q κ m u = u := by
  apply value_injective period
  rw [sobolevGradientProjection_value]
  exact (gradientSpace period κ m).starProjection_eq_self_iff.mpr hu

/-- Every actual derivative word of a lifted pressure gradient remains in the lifted gradient space. -/
theorem word_gradient {q n : ℕ} (hn : n ≤ q) (κ : ℝ) (m : Vector3)
    (u : SobolevSpace period q) (hu : value period u ∈ gradientSpace period κ m)
    (w : Fin n → Fin 4) : word period u hn w ∈ gradientSpace period κ m := by
  apply (gradientSpace period κ m).starProjection_eq_self_iff.mp
  change gradientProjection period κ m (word period u hn w) = word period u hn w
  rw [← sobolevGradientProjection_word period hn κ m u w,
    sobolevGradientProjection_self period κ m u hu]

end EulerSobolevWordConstraints
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every energy-order word of the actual heat-regularized mild solution obeys its genuine L² differential equation. -/

noncomputable section

namespace EulerRegularizedWordEquation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevHeatGenerator EulerMildWordEquation EulerMildTopWord EulerRegularizedTopBlocks
  EulerHeatRegularizedPaths EulerVolterraConvolution EulerMetricHeatEnergy EulerSobolevWordConstraints
  EulerDivergenceFreeHeat EulerGaussianCylinderHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A genuinely regularized derivative word as a bounded map from the source Sobolev space into H². -/
def regularizedWordBlock {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4) :
    SobolevSpace period q →L[ℝ] SobolevSpace period 2 :=
  (boundedWordBlock period 2 m (by omega : 2+m ≤ q+3) w).comp (heatRegularizer period q n)

/-- Every concrete regularized word block commutes with the actual heat semigroup. -/
theorem regularizedWordBlock_heat {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (v : NNReal) (u : SobolevSpace period q) :
    regularizedWordBlock period hm n w (heatOperator period q v u) =
      heatOperator period 2 v (regularizedWordBlock period hm n w u) := by
  change boundedWordBlock period 2 m (by omega) w (heatRegularizer period q n (heatOperator period q v u)) = _
  rw [heatRegularizer_heat, boundedWordBlock_heat]
  rfl

/-- Its underlying field is exactly heat applied to the actual energy-order derivative of the unregularized state. -/
theorem regularizedWordBlock_value {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (u : SobolevSpace period (q+1)) :
    value period (regularizedWordBlock period hm n w (truncateOperator period q u)) =
      cylinderHeat period (regularizerVariance n) (word period u hm w) := by
  change value period (boundedWordBlock period 2 m (by omega) w
    (heatRegularizer period q n (truncateOperator period q u))) = _
  rw [boundedWordBlock_value, heatRegularizer_truncate]
  exact heatRegularizer_word period n hm w u

/-- The actual regularized energy-order word path. -/
def regularizedWordPath {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    C(Icc (0 : ℝ) T, SobolevSpace period 2) :=
  mapPath period T ((regularizedWordBlock period hm n w).comp (truncateOperator period q)) u

/-- At depth two the actual Laplacian evaluation is exactly the original genuine jet Laplacian. -/
theorem laplacianEvaluation_two (u : SobolevSpace period 2) :
    laplacianEvaluation period 2 (le_refl 2) u = jetLaplacian period (toJet period u) := by
  rw [laplacianEvaluation_apply, jetLaplacian]
  exact Finset.sum_congr rfl (fun i _ => (toJet_word period u (le_refl 2) (fun _ : Fin 2 => i)).symm)

/-- Every regularized word at the full solution energy order satisfies the actual time PDE, with no top-order differentiability premise. -/
theorem regularized_word_hasDerivAt {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r)))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT (regularizedWordPath period hm n w T u) r))
      (ν • jetLaplacian period (toJet period (regularizedWordPath period hm n w T u ⟨t, ht.1.le, ht.2.le⟩)) +
        value period (regularizedWordBlock period hm n w (f ⟨t, ht.1.le, ht.2.le⟩))) t := by
  have h := viscous_mild_block_hasDerivAt period (le_refl 2)
    (regularizedWordBlock period hm n w) (regularizedWordBlock_heat period hm n w)
    ν hν T hT u₀ (fun t _ => f t) (f.continuous.comp continuous_fst) u hsol t ht
  rw [laplacianEvaluation_two] at h
  exact h

/-- Actual energy-order word regularization preserves lifted divergence-freeness. -/
theorem regularized_word_divergenceFree {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (κ : ℝ) (m₀ : Vector3) (u : SobolevSpace period (q+1))
    (hu : value period u ∈ divergenceFreeSpace period κ m₀) :
    value period (regularizedWordBlock period hm n w (truncateOperator period q u)) ∈
      divergenceFreeSpace period κ m₀ := by
  rw [regularizedWordBlock_value]
  apply (gradientSpace period κ m₀).orthogonalProjectionOnto_eq_zero_iff.mp
  apply Subtype.ext
  change gradientProjection period κ m₀ (cylinderHeat period (regularizerVariance n) (word period u hm w)) = 0
  rw [gradientProjection_cylinderHeat]
  have hz : gradientProjection period κ m₀ (word period u hm w) = 0 := by
    have h := (gradientSpace period κ m₀).orthogonalProjectionOnto_eq_zero_iff.mpr
      (word_divergenceFree period hm κ m₀ u hu w)
    exact congrArg Subtype.val h
  rw [hz, map_zero]

end EulerRegularizedWordEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual energy-order regularized words converge uniformly in time and preserve pressure closedness. -/

noncomputable section

namespace EulerRegularizedWordEquation

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerMildWordEquation EulerMildTopWord EulerHeatRegularizedPaths EulerVolterraConvolution
  EulerSobolevWordConstraints EulerDivergenceFreeHeat EulerGaussianCylinderHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The unregularized energy-order word retained as an actual H⁰ time path. -/
def energyWordPath {q m : ℕ} (hm : m ≤ q+1) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    C(Icc (0 : ℝ) T, SobolevSpace period 0) :=
  mapPath period T (boundedWordBlock period 0 m (by omega : 0+m ≤ q+1) w) u

/-- The actual regularized energy word is exactly the L² value of its genuine H⁰ heat path. -/
theorem regularizedWordPath_heat_value {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    (valueOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T) (regularizedWordPath period hm n w T u) =
      (valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)
        (pathHeat period 0 T (regularizerVariance n) (energyWordPath period hm w T u)) := by
  apply ContinuousMap.ext
  intro t
  change value period (regularizedWordBlock period hm n w (truncateOperator period q (u t))) =
    value period (heatOperator period 0 (regularizerVariance n) (boundedWordBlock period 0 m (by omega) w (u t)))
  rw [regularizedWordBlock_value, heatOperator_value, boundedWordBlock_value]

/-- Every actual energy-order word of the regularized mild solution converges uniformly in L² time paths, including the top order. -/
theorem regularizedWordPath_value_tendsto {q m : ℕ} (hm : m ≤ q+1) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    Filter.Tendsto (fun n => (valueOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (regularizedWordPath period hm n w T u)) Filter.atTop
      (𝓝 ((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T) (energyWordPath period hm w T u))) := by
  let v := energyWordPath period hm w T u
  have h := (pathHeat_continuous period T v).continuousAt.tendsto.comp regularizerVariance_tendsto
  have hzero : pathHeat period 0 T 0 v = v := by
    apply ContinuousMap.ext
    intro t
    exact heatOperator_zero period (v t)
  rw [hzero] at h
  have hv := ((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)).continuous.continuousAt.tendsto.comp h
  simpa only [regularizedWordPath_heat_value, Function.comp_def] using hv

/-- Genuine heat smoothing preserves the lifted gradient subspace. -/
theorem cylinderHeat_gradient (κ : ℝ) (m : Vector3) (v : NNReal) (p : LiftL2 period)
    (hp : p ∈ gradientSpace period κ m) : cylinderHeat period v p ∈ gradientSpace period κ m := by
  apply (gradientSpace period κ m).starProjection_eq_self_iff.mp
  change gradientProjection period κ m (cylinderHeat period v p) = cylinderHeat period v p
  rw [gradientProjection_cylinderHeat]
  have hproj : gradientProjection period κ m p = p := (gradientSpace period κ m).starProjection_eq_self_iff.mpr hp
  rw [hproj]

/-- Every regularized pressure word stays in the actual lifted gradient space, without assuming an unregularized derivative of that order. -/
theorem regularizedWordBlock_gradient {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (κ : ℝ) (m₀ : Vector3) (p : SobolevSpace period q)
    (hp : value period p ∈ gradientSpace period κ m₀) :
    value period (regularizedWordBlock period hm n w p) ∈ gradientSpace period κ m₀ := by
  change value period (boundedWordBlock period 2 m (by omega) w (heatRegularizer period q n p)) ∈ _
  rw [boundedWordBlock_value]
  apply word_gradient period (by omega : m ≤ q+3) κ m₀ (heatRegularizer period q n p) _ w
  rw [heatRegularizer_value]
  exact cylinderHeat_gradient period κ m₀ (regularizerVariance n) (value period p) hp

end EulerRegularizedWordEquation
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine gradient energy and maximal-regularity estimates for smooth Sobolev heat solutions. -/

noncomputable section

namespace EulerHeatGradientEnergy

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerPressureSpatialRegularity
  EulerCylinderSobolev EulerCylinderSobolevSpace EulerSobolevLaplacian EulerSobolevHeatGenerator
  EulerLiftedWeakDerivative
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual sum of the four first-derivative L² energies. -/
def gradientEnergy (u : SobolevSpace period 1) : ℝ :=
  ∑ i : Fin 4, ‖value period (derivativeOperator period 0 i u)‖ ^ 2

/-- Gradient energy is nonnegative. -/
theorem gradientEnergy_nonneg (u : SobolevSpace period 1) : 0 ≤ gradientEnergy period u :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

/-- Gradient energy is a continuous function of the actual H¹ field. -/
theorem gradientEnergy_continuous : Continuous (gradientEnergy period) := by
  apply continuous_finsetSum
  intro i _
  exact (((valueOperator period 0).continuous.comp (derivativeOperator period 0 i).continuous).norm).pow 2

/-- Genuine strong-derivative integration by parts identifies the full gradient pairing with the Laplacian. -/
theorem gradient_pairing (u : SobolevSpace period 2) (v : SobolevSpace period 1) :
    (∑ i : Fin 4, ⟪value period (derivativeOperator period 1 i u),
      value period (derivativeOperator period 0 i v)⟫_ℝ) =
      -⟪laplacianEvaluation period 2 (by norm_num) u, value period v⟫_ℝ := by
  have hi (i : Fin 4) : ⟪value period (derivativeOperator period 1 i u),
      value period (derivativeOperator period 0 i v)⟫_ℝ =
      -⟪value period (derivativeOperator period 0 i (derivativeOperator period 1 i u)), value period v⟫_ℝ := by
    have h := translation_derivative_pairing period (standardDirection i)
      (value period (derivativeOperator period 1 i u))
      (value period (derivativeOperator period 0 i (derivativeOperator period 1 i u)))
      (value period v) (value period (derivativeOperator period 0 i v))
      (derivativeOperator_hasDerivAt period i (derivativeOperator period 1 i u))
      (derivativeOperator_hasDerivAt period i v)
    linarith
  rw [← laplacianOperator_value period u, laplacianOperator_apply]
  change _ = -⟪(valueOperator period 0) (∑ i : Fin 4, _), value period v⟫_ℝ
  rw [map_sum, sum_inner]
  simp only [hi, Finset.sum_neg_distrib]
  rfl

/-- Actual L² time derivatives of the first spatial derivatives determine the gradient-energy derivative. -/
theorem gradient_energy_hasDerivAt (u : ℝ → SobolevSpace period 2) (v : SobolevSpace period 1) (t : ℝ)
    (hd : ∀ i : Fin 4, HasDerivAt (fun s => value period (derivativeOperator period 1 i (u s)))
      (value period (derivativeOperator period 0 i v)) t) :
    HasDerivAt (fun s => gradientEnergy period (truncateOperator period 1 (u s)))
      (-2 * ⟪laplacianEvaluation period 2 (by norm_num) (u t), value period v⟫_ℝ) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => (hd i).norm_sq)
  have he : (∑ i : Fin 4, 2 * ⟪value period (derivativeOperator period 1 i (u t)),
      value period (derivativeOperator period 0 i v)⟫_ℝ) =
      -2 * ⟪laplacianEvaluation period 2 (by norm_num) (u t), value period v⟫_ℝ := by
    rw [← Finset.mul_sum, gradient_pairing]
    ring
  rw [he] at h
  exact h

omit [Fact (0 < period)] in
/-- The scalar Young bound with the exact viscosity scaling used by maximal regularity. -/
theorem viscosity_young (ν x y : ℝ) (hν : 0 < ν) : 2*x*y ≤ ν*x^2 + ν⁻¹*y^2 := by
  have h := div_nonneg (sq_nonneg (ν*x-y)) hν.le
  have he : (ν*x-y)^2 / ν = ν*x^2 - 2*x*y + ν⁻¹*y^2 := by
    field_simp
    ring
  rw [he] at h
  linarith

/-- The true heat gradient energy absorbs the source without differentiating the source in its bound. -/
theorem heat_gradient_energy_hasDerivAt (u : ℝ → SobolevSpace period 3)
    (f : SobolevSpace period 1) (ν t : ℝ)
    (hd : ∀ i : Fin 4, HasDerivAt (fun s => value period (derivativeOperator period 2 i (u s)))
      (value period (derivativeOperator period 0 i (ν • laplacianOperator period 1 (u t) + f))) t) :
    HasDerivAt (fun s => gradientEnergy period (restrictOperator period (by norm_num : 1 ≤ 3) (u s)))
      (-2 * ⟪laplacianEvaluation period 3 (by norm_num) (u t),
        ν • laplacianEvaluation period 3 (by norm_num) (u t) + value period f⟫_ℝ) t := by
  have h := gradient_energy_hasDerivAt period (fun s => truncateOperator period 2 (u s))
    (ν • laplacianOperator period 1 (u t) + f) t hd
  have he : laplacianEvaluation period 2 (by norm_num) (truncateOperator period 2 (u t)) =
      laplacianEvaluation period 3 (by norm_num) (u t) := by
    rw [laplacianEvaluation_apply, laplacianEvaluation_apply]
    rfl
  change HasDerivAt _ (-2 * ⟪laplacianEvaluation period 2 _ (truncateOperator period 2 (u t)),
    ν • value period (laplacianOperator period 1 (u t)) + value period f⟫_ℝ) t at h
  rw [he, laplacianOperator_value] at h
  exact h

/-- The actual derivative of gradient energy controls the full L² Laplacian with no source derivative loss. -/
theorem heat_gradient_energy_bound (u : ℝ → SobolevSpace period 3)
    (f : SobolevSpace period 1) (ν t : ℝ) (hν : 0 < ν)
    (hd : ∀ i : Fin 4, HasDerivAt (fun s => value period (derivativeOperator period 2 i (u s)))
      (value period (derivativeOperator period 0 i (ν • laplacianOperator period 1 (u t) + f))) t) :
    deriv (fun s => gradientEnergy period (restrictOperator period (by norm_num : 1 ≤ 3) (u s))) t ≤
      -ν * ‖laplacianEvaluation period 3 (by norm_num) (u t)‖^2 + ν⁻¹ * ‖value period f‖^2 := by
  rw [(heat_gradient_energy_hasDerivAt period u f ν t hd).deriv, inner_add_right, inner_smul_right,
    real_inner_self_eq_norm_sq]
  have hb := norm_inner_le_norm (𝕜 := ℝ) (laplacianEvaluation period 3 (by norm_num) (u t)) (value period f)
  rw [Real.norm_eq_abs] at hb
  have hc := neg_le_abs ⟪laplacianEvaluation period 3 (by norm_num) (u t), value period f⟫_ℝ
  have hy := viscosity_young ν ‖laplacianEvaluation period 3 (by norm_num) (u t)‖ ‖value period f‖ hν
  nlinarith


end EulerHeatGradientEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Integrated genuine heat gradient energy, with the source measured only in L². -/

noncomputable section

namespace EulerHeatGradientEnergy

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevLaplacian EulerSobolevHeatGenerator
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual integrated heat energy gains the full Laplacian in L² time without a source derivative in the bound. -/
theorem heat_laplacian_integral_bound (u : ℝ → SobolevSpace period 3)
    (f : ℝ → SobolevSpace period 1) (ν s t : ℝ) (hν : 0 < ν) (hst : s ≤ t)
    (hu : ContinuousOn u (Icc s t)) (hf : ContinuousOn f (Icc s t))
    (hd : ∀ r ∈ Ioo s t, ∀ i : Fin 4,
      HasDerivAt (fun a => value period (derivativeOperator period 2 i (u a)))
        (value period (derivativeOperator period 0 i (ν • laplacianOperator period 1 (u r) + f r))) r) :
    ν * (∫ r in s..t, ‖laplacianEvaluation period 3 (by norm_num) (u r)‖^2) ≤
      gradientEnergy period (restrictOperator period (by norm_num : 1 ≤ 3) (u s)) +
        ν⁻¹ * (∫ r in s..t, ‖value period (f r)‖^2) := by
  let G := fun r => gradientEnergy period (restrictOperator period (by norm_num : 1 ≤ 3) (u r))
  let L := fun r => ‖laplacianEvaluation period 3 (by norm_num) (u r)‖^2
  let F := fun r => ‖value period (f r)‖^2
  have hG : ContinuousOn G (Icc s t) :=
    (gradientEnergy_continuous period).comp_continuousOn
      ((restrictOperator period (by norm_num : 1 ≤ 3)).continuous.comp_continuousOn hu)
  have hL : ContinuousOn L (Icc s t) :=
    (((laplacianEvaluation period 3 (by norm_num)).continuous.comp_continuousOn hu).norm).pow 2
  have hF : ContinuousOn F (Icc s t) :=
    (((valueOperator period 1).continuous.comp_continuousOn hf).norm).pow 2
  have hLi : IntervalIntegrable L volume s t := hL.intervalIntegrable_of_Icc hst
  have hFi : IntervalIntegrable F volume s t := hF.intervalIntegrable_of_Icc hst
  have hφ : IntegrableOn (fun r => -ν * L r + ν⁻¹ * F r) (Icc s t) :=
    ((hL.const_mul (-ν)).add (hF.const_mul ν⁻¹)).integrableOn_Icc
  have hdiff : ∀ r ∈ Ioo s t, HasDerivAt G (deriv G r) r := by
    intro r hr
    exact (heat_gradient_energy_hasDerivAt period u (f r) ν r (hd r hr)).differentiableAt.hasDerivAt
  have hb : ∀ r ∈ Ioo s t, deriv G r ≤ -ν * L r + ν⁻¹ * F r := by
    intro r hr
    exact heat_gradient_energy_bound period u (f r) ν r hν (hd r hr)
  have hi := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hst hG
    (fun r hr => (hdiff r hr).hasDerivWithinAt) hφ hb
  rw [intervalIntegral.integral_add (hLi.const_mul (-ν)) (hFi.const_mul ν⁻¹),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hi
  have hnonneg := gradientEnergy_nonneg period (restrictOperator period (by norm_num : 1 ≤ 3) (u t))
  change G t - G s ≤ -ν * (∫ r in s..t, L r) + ν⁻¹ * (∫ r in s..t, F r) at hi
  change 0 ≤ G t at hnonneg
  change ν * (∫ r in s..t, L r) ≤ G s + ν⁻¹ * (∫ r in s..t, F r)
  linarith

end EulerHeatGradientEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact L² Hessian coercivity from actual commuting strong derivatives. -/

noncomputable section

namespace EulerHeatGradientEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerSobolevLaplacian EulerSobolevHeatGenerator

variable (period : ℝ) [Fact (0 < period)]

/-- The actual sum of all sixteen second-coordinate L² energies. -/
def hessianEnergy (u : SobolevSpace period 2) : ℝ :=
  ∑ j : Fin 4, ∑ i : Fin 4, ‖value period (derivativeOperator period 0 i
    (derivativeOperator period 1 j u))‖^2

/-- One row of the genuine Hessian energy is the corresponding gradient-Laplacian pairing. -/
theorem hessian_row_identity (u : SobolevSpace period 3) (j : Fin 4) :
    (∑ i : Fin 4, ‖value period (derivativeOperator period 1 i (derivativeOperator period 2 j u))‖^2) =
      -⟪value period (derivativeOperator period 2 j u),
        value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ := by
  have h := gradient_pairing period (derivativeOperator period 2 j u)
    (truncateOperator period 1 (derivativeOperator period 2 j u))
  have he : laplacianEvaluation period 2 (by norm_num) (derivativeOperator period 2 j u) =
      value period (derivativeOperator period 0 j (laplacianOperator period 1 u)) := by
    rw [← laplacianOperator_value, laplacian_derivative]
  rw [he, value_truncateOperator] at h
  have h' := h.trans (congrArg Neg.neg (real_inner_comm (F := LiftL2 period)
      (value period (derivativeOperator period 2 j u))
      (value period (derivativeOperator period 0 j (laplacianOperator period 1 u)))))
  convert h' using 1
  apply Finset.sum_congr rfl
  intro i _
  exact (real_inner_self_eq_norm_sq (value period (derivativeOperator period 1 i
    (derivativeOperator period 2 j u)))).symm

/-- The sum of the genuine gradient-Laplacian pairings is minus the Laplacian norm squared. -/
theorem laplacian_gradient_pairing (u : SobolevSpace period 3) :
    (∑ j : Fin 4, ⟪value period (derivativeOperator period 2 j u),
      value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ) =
      -‖laplacianEvaluation period 3 (by norm_num) u‖^2 := by
  have hp := gradient_pairing period (truncateOperator period 2 u) (laplacianOperator period 1 u)
  have he : laplacianEvaluation period 2 (by norm_num) (truncateOperator period 2 u) =
      laplacianEvaluation period 3 (by norm_num) u := by
    rw [laplacianEvaluation_apply, laplacianEvaluation_apply]
    rfl
  rw [he, laplacianOperator_value, real_inner_self_eq_norm_sq] at hp
  exact hp

/-- All genuine second-coordinate derivatives are controlled exactly by the Laplacian. -/
theorem hessianEnergy_eq_laplacian (u : SobolevSpace period 3) :
    hessianEnergy period (truncateOperator period 2 u) =
      ‖laplacianEvaluation period 3 (by norm_num) u‖^2 := by
  calc
    _ = ∑ j : Fin 4, -⟪value period (derivativeOperator period 2 j u),
        value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ :=
      Finset.sum_congr rfl (fun j _ => hessian_row_identity period u j)
    _ = -(∑ j : Fin 4, ⟪value period (derivativeOperator period 2 j u),
        value period (derivativeOperator period 0 j (laplacianOperator period 1 u))⟫_ℝ) :=
      Finset.sum_neg_distrib _
    _ = _ := by rw [laplacian_gradient_pairing, neg_neg]

end EulerHeatGradientEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine H² bound by H¹ and the cylinder Laplacian, used in strong maximal-regularity limits. -/

noncomputable section

namespace EulerSobolevEllipticBound

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeatGenerator EulerHeatGradientEnergy

variable (period : ℝ) [Fact (0 < period)]

/-- Every actual second derivative word is bounded by the full genuine Hessian energy. -/
theorem second_word_sq_le_hessian (u : SobolevSpace period 2) (w : Fin 2 → Fin 4) :
    ‖word period u (le_refl 2) w‖^2 ≤ hessianEnergy period u := by
  have hw : Fin.snoc (Fin.snoc (Fin.elim0 : Fin 0 → Fin 4) (w 0)) (w 1) = w := by
    funext i
    fin_cases i <;> rfl
  have he : word period u (le_refl 2) w =
      value period (derivativeOperator period 0 (w 0) (derivativeOperator period 1 (w 1) u)) := by
    change u.val ⟨⟨2, _⟩, w⟩ = u.val ⟨⟨2, _⟩, Fin.snoc (Fin.snoc Fin.elim0 (w 0)) (w 1)⟩
    rw [hw]
  rw [he]
  exact (Finset.single_le_sum (fun i _ => sq_nonneg
    ‖value period (derivativeOperator period 0 i (derivativeOperator period 1 (w 1) u))‖)
    (Finset.mem_univ (w 0))).trans
    (Finset.single_le_sum (fun j _ => Finset.sum_nonneg (fun i _ => sq_nonneg
      ‖value period (derivativeOperator period 0 i (derivativeOperator period 1 j u))‖))
      (Finset.mem_univ (w 1)))

/-- The complete H² norm is controlled by its H¹ restriction and the actual Hessian energy. -/
theorem H2_norm_sq_le (u : SobolevSpace period 2) :
    ‖u‖^2 ≤ ‖truncateOperator period 1 u‖^2 + hessianEnergy period u := by
  have hh : 0 ≤ hessianEnergy period u := Finset.sum_nonneg (fun j _ =>
    Finset.sum_nonneg (fun i _ => sq_nonneg _))
  have hB : 0 ≤ ‖truncateOperator period 1 u‖^2 + hessianEnergy period u :=
    add_nonneg (sq_nonneg _) hh
  apply (Real.le_sqrt (norm_nonneg u) hB).mp
  change ‖u.val‖ ≤ _
  apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
  rintro ⟨⟨n, hn⟩, w⟩
  apply Real.le_sqrt_of_sq_le
  by_cases hlow : n ≤ 1
  · have hnorm : ‖u.val ⟨⟨n, hn⟩, w⟩‖ ≤ ‖truncateOperator period 1 u‖ :=
      word_norm_le period (truncateOperator period 1 u) ⟨⟨n, Nat.lt_succ_of_le hlow⟩, w⟩
    nlinarith [norm_nonneg (u.val ⟨⟨n, hn⟩, w⟩), norm_nonneg (truncateOperator period 1 u)]
  · have hn2 : n = 2 := by omega
    subst n
    exact (second_word_sq_le_hessian period u w).trans (le_add_of_nonneg_left (sq_nonneg _))

/-- The actual finite Sobolev elliptic estimate has no Fourier or inverse-operator assumption. -/
theorem H2_norm_sq_le_laplacian (u : SobolevSpace period 3) :
    ‖truncateOperator period 2 u‖^2 ≤ ‖restrictOperator period (by norm_num : 1 ≤ 3) u‖^2 +
      ‖laplacianEvaluation period 3 (by norm_num) u‖^2 := by
  have h := H2_norm_sq_le period (truncateOperator period 2 u)
  rw [hessianEnergy_eq_laplacian] at h
  exact h

end EulerSobolevEllipticBound
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual Bochner L² time spaces and continuous-path embeddings used by maximal regularity. -/

noncomputable section

namespace EulerTimeLp

open MeasureTheory Set EulerVolterraConvolution
open scoped Topology ENNReal

/-- Lebesgue time measure restricted to the prescribed compact evolution interval. -/
def timeMeasure (T : ℝ) : Measure ℝ := volume.restrict (Icc 0 T)

/-- The actual compact time measure is finite. -/
instance timeMeasureFinite (T : ℝ) : IsFiniteMeasure (timeMeasure T) := by
  unfold timeMeasure
  infer_instance

/-- The actual Bochner L² space of time-dependent values in a normed space. -/
abbrev TimeLp (T : ℝ) (E : Type*) [NormedAddCommGroup E] := Lp E 2 (timeMeasure T)

variable {E : Type*} [NormedAddCommGroup E]

/-- A continuous compact-time path is genuinely square integrable after clamping. -/
theorem path_memLp (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) :
    MemLp (extendPath T hT f) 2 (timeMeasure T) :=
  MemLp.of_bound (extendPath_continuous T hT f).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall (extendPath_norm_le T hT f))

/-- A continuous time path represented in the actual Bochner L² space. -/
def pathLp (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) : TimeLp T E :=
  (path_memLp T hT f).toLp (extendPath T hT f)

/-- The Bochner path representative is the genuine clamped continuous path almost everywhere. -/
theorem pathLp_ae (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) :
    (pathLp T hT f : ℝ → E) =ᵐ[timeMeasure T] extendPath T hT f :=
  (path_memLp T hT f).coeFn_toLp

/-- The continuous-path inclusion obeys the actual finite-time L² norm bound. -/
theorem pathLp_bound (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) :
    ‖pathLp T hT f‖ ≤ (measureUnivNNReal (timeMeasure T) : ℝ) ^ (1/2 : ℝ) * ‖f‖ := by
  have hh : ‖pathLp T hT f‖ ≤ (measureUnivNNReal (timeMeasure T) : ℝ) ^ (ENNReal.toReal 2)⁻¹ * ‖f‖ := by
    apply Lp.norm_le_of_ae_bound (norm_nonneg f)
    filter_upwards [pathLp_ae T hT f] with t ht
    rw [ht]
    exact extendPath_norm_le T hT f t
  simpa using hh

/-- The actual path embedding preserves subtraction. -/
theorem pathLp_sub (T : ℝ) (hT : 0 ≤ T) (f g : C(Icc (0 : ℝ) T, E)) :
    pathLp T hT (f-g) = pathLp T hT f - pathLp T hT g := by
  apply Lp.ext
  filter_upwards [pathLp_ae T hT (f-g), pathLp_ae T hT f, pathLp_ae T hT g,
    Lp.coeFn_sub (pathLp T hT f) (pathLp T hT g)] with t h1 h2 h3 h4
  simp only [Pi.sub_apply] at h4
  rw [h1, h4, h2, h3]
  rfl

/-- Uniform convergence of actual continuous paths implies convergence in actual L² time. -/
theorem pathLp_tendsto (T : ℝ) (hT : 0 ≤ T) (f : ℕ → C(Icc (0 : ℝ) T, E))
    (g : C(Icc (0 : ℝ) T, E)) (h : Filter.Tendsto f Filter.atTop (𝓝 g)) :
    Filter.Tendsto (fun n => pathLp T hT (f n)) Filter.atTop (𝓝 (pathLp T hT g)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hn := (h.sub_const g).norm
  simp only [sub_self, norm_zero] at hn
  have hb : ∀ n, ‖pathLp T hT (f n) - pathLp T hT g‖ ≤
      (measureUnivNNReal (timeMeasure T) : ℝ) ^ (1/2 : ℝ) * ‖f n-g‖ := by
    intro n
    rw [← pathLp_sub]
    exact pathLp_bound T hT _
  apply squeeze_zero (fun _ => norm_nonneg _) hb
  simpa only [mul_zero] using hn.const_mul ((measureUnivNNReal (timeMeasure T) : ℝ) ^ (1/2 : ℝ))

/-- The actual Bochner L² norm squared is the integral of the squared pointwise norm, also for Banach targets. -/
theorem norm_sq_eq_integral (T : ℝ) (f : TimeLp T E) :
    ‖f‖^2 = ∫ t, ‖f t‖^2 ∂timeMeasure T := by
  rw [Lp.norm_def, MemLp.eLpNorm_eq_integral_rpow_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞) (Lp.memLp f)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg (fun _ => sq_nonneg _)) _)]
  rw [inv_eq_one_div, ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))]

/-- The actual L² time norm of a continuous path is its classical time energy integral. -/
theorem pathLp_norm_sq (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) :
    ‖pathLp T hT f‖^2 = ∫ t in (0 : ℝ)..T, ‖extendPath T hT f t‖^2 := by
  rw [norm_sq_eq_integral]
  have he : (∫ t, ‖pathLp T hT f t‖^2 ∂timeMeasure T) =
      ∫ t in Icc 0 T, ‖extendPath T hT f t‖^2 := by
    apply integral_congr_ae
    filter_upwards [pathLp_ae T hT f] with t ht
    rw [ht]
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]

end EulerTimeLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine L²-time H² estimate for regularized heat solutions, with only L² forcing. -/

noncomputable section

namespace EulerHeatMaximalEstimate

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevLaplacian
  EulerSobolevHeatGenerator EulerHeatGradientEnergy EulerSobolevEllipticBound EulerTimeLp
  EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual gradient energy is bounded by four times the complete H¹ norm squared. -/
theorem gradientEnergy_bound (u : SobolevSpace period 1) : gradientEnergy period u ≤ 4*‖u‖^2 := by
  unfold gradientEnergy
  calc
    _ ≤ ∑ _i : Fin 4, ‖u‖^2 := Finset.sum_le_sum fun i _ => by
      have h := (value_norm_le period (derivativeOperator period 0 i u)).trans (derivativeOperator_bound period i u)
      nlinarith [norm_nonneg (value period (derivativeOperator period 0 i u)), norm_nonneg u]
    _ = _ := by simp

omit [Fact (0 < period)] in
/-- Integrating a continuous scalar upper bound by a constant plus another continuous function. -/
theorem integral_le_constant_add (f g : ℝ → ℝ) (c T : ℝ) (hT : 0 ≤ T)
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ t ∈ Icc 0 T, f t ≤ c + g t) :
    (∫ t in (0 : ℝ)..T, f t) ≤ T*c + ∫ t in (0 : ℝ)..T, g t := by
  have h := intervalIntegral.integral_mono_on hT (hf.intervalIntegrable (μ := volume) 0 T)
    (((continuous_const (y := c)).add hg).intervalIntegrable (μ := volume) 0 T) hfg
  change (∫ t in (0 : ℝ)..T, f t) ≤ ∫ t in (0 : ℝ)..T, c + g t at h
  rw [intervalIntegral.integral_add (intervalIntegrable_const) (hg.intervalIntegrable (μ := volume) 0 T),
    intervalIntegral.integral_const] at h
  simpa only [sub_zero, smul_eq_mul] using h

/-- The actual pointwise elliptic estimate with the lower Sobolev path norm as a uniform bound. -/
theorem path_H2_point_bound (T : ℝ) (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, SobolevSpace period 3)) (t : ℝ) :
    ‖truncateOperator period 2 (extendPath T hT u t)‖^2 ≤
      ‖(restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u‖^2 +
        ‖laplacianEvaluation period 3 (by norm_num) (extendPath T hT u t)‖^2 := by
  let low := (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u
  have h := H2_norm_sq_le_laplacian period (extendPath T hT u t)
  have hl := extendPath_norm_le T hT low t
  change ‖restrictOperator period (by norm_num : 1 ≤ 3) (extendPath T hT u t)‖ ≤ ‖low‖ at hl
  change _ ≤ ‖low‖^2 + _
  nlinarith [norm_nonneg (restrictOperator period (by norm_num : 1 ≤ 3) (extendPath T hT u t)), norm_nonneg low]

/-- The actual H² time norm is bounded by the H¹ path norm and the genuine Laplacian time integral. -/
theorem time_H2_elliptic_bound (T : ℝ) (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, SobolevSpace period 3)) :
    ‖pathLp T hT ((truncateOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)‖^2 ≤
      T * ‖(restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u‖^2 +
        ∫ t in (0 : ℝ)..T, ‖laplacianEvaluation period 3 (by norm_num) (extendPath T hT u t)‖^2 := by
  let high := (truncateOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T) u
  have hhigh : Continuous (fun t => ‖extendPath T hT high t‖^2) :=
    ((extendPath_continuous T hT high).norm).pow 2
  have hLap : Continuous (fun t => ‖laplacianEvaluation period 3 (by norm_num) (extendPath T hT u t)‖^2) :=
    (((laplacianEvaluation period 3 (by norm_num)).continuous.comp (extendPath_continuous T hT u)).norm).pow 2
  rw [pathLp_norm_sq]
  exact integral_le_constant_add _ _ _ T hT hhigh hLap (fun t _ => path_H2_point_bound period T hT u t)

/-- The true heat PDE bounds the full L²-time H² norm by H¹ data and undifferentiated L² forcing. -/
theorem heat_time_H2_bound (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period 3))
    (f : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hd : ∀ t ∈ Ioo 0 T, ∀ i : Fin 4,
      HasDerivAt (fun s => value period (derivativeOperator period 2 i (extendPath T hT u s)))
        (value period (derivativeOperator period 0 i
          (ν • laplacianOperator period 1 (extendPath T hT u t) + extendPath T hT f t))) t) :
    ‖pathLp T hT ((truncateOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)‖^2 ≤
      (T + 4*ν⁻¹) * ‖(restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u‖^2 +
        (ν⁻¹)^2 * ‖pathLp T hT ((valueOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T) f)‖^2 := by
  let low := (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u
  let source := (valueOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T) f
  let L := ∫ t in (0 : ℝ)..T, ‖laplacianEvaluation period 3 (by norm_num) (extendPath T hT u t)‖^2
  have he := heat_laplacian_integral_bound period (extendPath T hT u) (extendPath T hT f) ν 0 T hν hT
    (extendPath_continuous T hT u).continuousOn (extendPath_continuous T hT f).continuousOn hd
  have hb := gradientEnergy_bound period (restrictOperator period (by norm_num : 1 ≤ 3) (extendPath T hT u 0))
  have hl := extendPath_norm_le T hT low 0
  change ‖restrictOperator period (by norm_num : 1 ≤ 3) (extendPath T hT u 0)‖ ≤ ‖low‖ at hl
  have hinit : gradientEnergy period (restrictOperator period (by norm_num : 1 ≤ 3) (extendPath T hT u 0)) ≤ 4*‖low‖^2 := by
    nlinarith [norm_nonneg (restrictOperator period (by norm_num : 1 ≤ 3) (extendPath T hT u 0)), norm_nonneg low]
  have hs : (∫ t in (0 : ℝ)..T, ‖value period (extendPath T hT f t)‖^2) = ‖pathLp T hT source‖^2 :=
    (pathLp_norm_sq T hT source).symm
  rw [hs] at he
  have hL : L ≤ 4*ν⁻¹*‖low‖^2 + (ν⁻¹)^2*‖pathLp T hT source‖^2 := by
    calc
      L = ν⁻¹*(ν*L) := by rw [← mul_assoc, inv_mul_cancel₀ hν.ne', one_mul]
      _ ≤ ν⁻¹*(4*‖low‖^2 + ν⁻¹*‖pathLp T hT source‖^2) :=
        mul_le_mul_of_nonneg_left (he.trans (add_le_add hinit le_rfl)) (inv_nonneg.mpr hν.le)
      _ = _ := by ring
  have hb2 := time_H2_elliptic_bound period T hT u
  change _ ≤ T*‖low‖^2 + L at hb2
  change _ ≤ (T+4*ν⁻¹)*‖low‖^2 + (ν⁻¹)^2*‖pathLp T hT source‖^2
  nlinarith

end EulerHeatMaximalEstimate
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong Cauchy convergence from a quadratic norm estimate in complete-space arguments. -/

namespace EulerQuadraticCauchy

open scoped Topology

/-- Replacing three vectors by equal vectors preserves a quadratic norm estimate. -/
theorem transport_quadratic_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (a b : ℝ) (x x' : X) (y y' : Y) (z z' : Z)
    (hx : x=x') (hy : y=y') (hz : z=z')
    (h : ‖x‖^2 ≤ a*‖y‖^2+b*‖z‖^2) : ‖x'‖^2 ≤ a*‖y'‖^2+b*‖z'‖^2 := by
  subst x'; subst y'; subst z'; exact h

/-- A quadratic norm estimate passes to actual strong limits in three normed spaces. -/
theorem limit_quadratic_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (U : ℕ → X) (F : ℕ → Y) (V : ℕ → Z) (u : X) (f : Y) (v : Z) (a b : ℝ)
    (hu : Filter.Tendsto U Filter.atTop (𝓝 u))
    (hf : Filter.Tendsto F Filter.atTop (𝓝 f))
    (hv : Filter.Tendsto V Filter.atTop (𝓝 v))
    (hb : ∀ n, ‖V n‖^2 ≤ a*‖U n‖^2+b*‖F n‖^2) : ‖v‖^2 ≤ a*‖u‖^2+b*‖f‖^2 := by
  exact le_of_tendsto_of_tendsto' (hv.norm.pow 2)
    (((hu.norm.pow 2).const_mul a).add ((hf.norm.pow 2).const_mul b)) hb

/-- A sequence whose squared differences are bounded by two Cauchy-sequence differences is Cauchy. -/
theorem cauchy_of_quadratic_bound {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (U : ℕ → X) (F : ℕ → Y) (V : ℕ → Z) (a b : ℝ)
    (hu : CauchySeq U) (hf : CauchySeq F)
    (hb : ∀ n m, ‖V n-V m‖^2 ≤ a*‖U n-U m‖^2 + b*‖F n-F m‖^2) : CauchySeq V := by
  have hU : Filter.Tendsto (fun p : ℕ×ℕ => ‖U p.1-U p.2‖) Filter.atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp hu
  have hF : Filter.Tendsto (fun p : ℕ×ℕ => ‖F p.1-F p.2‖) Filter.atTop (𝓝 0) := by
    simpa only [dist_eq_norm] using cauchySeq_iff_tendsto_dist_atTop_0.mp hf
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simp only [dist_eq_norm]
  apply squeeze_zero (fun p : ℕ×ℕ => norm_nonneg (V p.1-V p.2)) (fun p : ℕ×ℕ => Real.le_sqrt_of_sq_le (hb p.1 p.2))
  have hlim := ((hU.pow 2).const_mul a).add ((hF.pow 2).const_mul b)
  simpa only [zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, add_zero, Real.sqrt_zero] using hlim.sqrt

end EulerQuadraticCauchy
end EulerChunkUnit

section EulerChunkUnit

/-! Strong L²-time H² Cauchy convergence from genuine heat energy, avoiding weak compactness. -/

noncomputable section

namespace EulerHeatMaximalCauchy

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevLaplacian
  EulerHeatMaximalEstimate EulerTimeLp EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A bounded linear observation preserves the difference form of the forced heat right hand side. -/
theorem linear_heat_rhs_sub {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (L : Y →L[ℝ] Z) (A : X →L[ℝ] Y) (ν : ℝ) (u v : X) (f g : Y) :
    L (ν • A (u-v)+(f-g)) = L (ν • A u+f)-L (ν • A v+g) := by
  rw [map_sub A, smul_sub, sub_add_sub_comm, map_sub L]

/-- The difference of two actual differentiated heat equations is the same linear equation with difference source. -/
theorem first_derivative_difference (T : ℝ) (hT : 0 ≤ T) (ν : ℝ)
    (u v : C(Icc (0 : ℝ) T, SobolevSpace period 3))
    (f g : C(Icc (0 : ℝ) T, SobolevSpace period 1)) (t : ℝ) (i : Fin 4)
    (hu : HasDerivAt (fun s => value period (derivativeOperator period 2 i (extendPath T hT u s)))
      (value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT u t) + extendPath T hT f t))) t)
    (hv : HasDerivAt (fun s => value period (derivativeOperator period 2 i (extendPath T hT v s)))
      (value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT v t) + extendPath T hT g t))) t) :
    HasDerivAt (fun s => value period (derivativeOperator period 2 i (extendPath T hT (u-v) s)))
      (value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT (u-v) t) + extendPath T hT (f-g) t))) t := by
  have h := hu.fun_sub hv
  have he : (fun s => value period (derivativeOperator period 2 i (extendPath T hT (u-v) s))) =
      fun s => value period (derivativeOperator period 2 i (extendPath T hT u s)) -
        value period (derivativeOperator period 2 i (extendPath T hT v s)) := by
    funext s
    exact map_sub ((valueOperator period 2).comp (derivativeOperator period 2 i))
      (u (projIcc 0 T hT s)) (v (projIcc 0 T hT s))
  have hr : value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT (u-v) t) + extendPath T hT (f-g) t)) =
      value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT u t) + extendPath T hT f t)) -
      value period (derivativeOperator period 0 i
        (ν • laplacianOperator period 1 (extendPath T hT v t) + extendPath T hT g t)) := by
    exact linear_heat_rhs_sub ((valueOperator period 0).comp (derivativeOperator period 0 i))
      (laplacianOperator period 1) ν (u (projIcc 0 T hT t)) (v (projIcc 0 T hT t))
      (f (projIcc 0 T hT t)) (g (projIcc 0 T hT t))
  rw [he, hr]
  exact h

/-- Restrict a regularized path to its actual H¹ topology. -/
def lowerPath (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period 3)) :
    C(Icc (0 : ℝ) T, SobolevSpace period 1) :=
  (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u

/-- Embed the actual H² restriction of a regularized path into L² time. -/
def higherTime (T : ℝ) (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, SobolevSpace period 3)) :
    TimeLp T (SobolevSpace period 2) :=
  pathLp T hT ((truncateOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)

/-- Embed the actual undifferentiated forcing into L² time. -/
def sourceTime (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period 1)) :
    TimeLp T (LiftL2 period) :=
  pathLp T hT ((valueOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T) f)

/-- The lower path restriction preserves differences. -/
theorem lowerPath_sub (T : ℝ) (u v : C(Icc (0 : ℝ) T, SobolevSpace period 3)) :
    lowerPath period T (u-v) = lowerPath period T u-lowerPath period T v :=
  map_sub ((restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ (Icc (0 : ℝ) T)) u v

/-- The actual higher time embedding preserves differences. -/
theorem higherTime_sub (T : ℝ) (hT : 0 ≤ T) (u v : C(Icc (0 : ℝ) T, SobolevSpace period 3)) :
    higherTime period T hT (u-v) = higherTime period T hT u-higherTime period T hT v := by
  let A := (truncateOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T)
  exact (congrArg (pathLp T hT) (map_sub A u v)).trans (pathLp_sub T hT (A u) (A v))

/-- The actual source time embedding preserves differences. -/
theorem sourceTime_sub (T : ℝ) (hT : 0 ≤ T) (f g : C(Icc (0 : ℝ) T, SobolevSpace period 1)) :
    sourceTime period T hT (f-g) = sourceTime period T hT f-sourceTime period T hT g := by
  let A := (valueOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T)
  exact (congrArg (pathLp T hT) (map_sub A f g)).trans (pathLp_sub T hT (A f) (A g))

/-- The true linear heat equation controls actual H² time differences by lower path and source differences. -/
theorem heat_H2_difference_bound (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u v : C(Icc (0 : ℝ) T, SobolevSpace period 3))
    (f g : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hd : ∀ t ∈ Ioo 0 T, ∀ i : Fin 4,
      HasDerivAt (fun s => value period (derivativeOperator period 2 i (extendPath T hT (u-v) s)))
        (value period (derivativeOperator period 0 i
          (ν • laplacianOperator period 1 (extendPath T hT (u-v) t) + extendPath T hT (f-g) t))) t) :
    ‖higherTime period T hT u-higherTime period T hT v‖^2 ≤
      (T+4*ν⁻¹)*‖lowerPath period T u-lowerPath period T v‖^2 +
      (ν⁻¹)^2*‖sourceTime period T hT f-sourceTime period T hT g‖^2 := by
  exact EulerQuadraticCauchy.transport_quadratic_bound (T+4*ν⁻¹) ((ν⁻¹)^2)
    (higherTime period T hT (u-v)) (higherTime period T hT u-higherTime period T hT v)
    (lowerPath period T (u-v)) (lowerPath period T u-lowerPath period T v)
    (sourceTime period T hT (f-g)) (sourceTime period T hT f-sourceTime period T hT g)
    (higherTime_sub period T hT u v) (lowerPath_sub period T u v) (sourceTime_sub period T hT f g)
    (heat_time_H2_bound period T hT ν hν (u-v) (f-g) hd)

/-- Actual regularized heat solutions which converge in H¹ and have Cauchy L² sources converge strongly in L² time with two full derivatives. -/
theorem heat_H2_cauchy (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period 3))
    (f : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hd : ∀ n t, t ∈ Ioo 0 T → ∀ i : Fin 4,
      HasDerivAt (fun s => value period (derivativeOperator period 2 i (extendPath T hT (u n) s)))
        (value period (derivativeOperator period 0 i
          (ν • laplacianOperator period 1 (extendPath T hT (u n) t) + extendPath T hT (f n) t))) t)
    (hu : CauchySeq (fun n => (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (u n)))
    (hf : CauchySeq (fun n => pathLp T hT ((valueOperator period 1).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (f n)))) :
    CauchySeq (fun n => pathLp T hT ((truncateOperator period 2).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (u n))) := by
  change CauchySeq (fun n => higherTime period T hT (u n))
  change CauchySeq (fun n => lowerPath period T (u n)) at hu
  change CauchySeq (fun n => sourceTime period T hT (f n)) at hf
  apply EulerQuadraticCauchy.cauchy_of_quadratic_bound
    (fun n => lowerPath period T (u n)) (fun n => sourceTime period T hT (f n))
    (fun n => higherTime period T hT (u n)) (T+4*ν⁻¹) ((ν⁻¹)^2) hu hf
  intro n m
  apply heat_H2_difference_bound period T hT ν hν (u n) (u m) (f n) (f m)
  intro t ht i
  exact first_derivative_difference period T hT ν (u n) (u m) (f n) (f m) t i
    (hd n t ht i) (hd m t ht i)

/-- Completeness constructs a genuine Bochner L²-time H² limit of the regularized heat solutions. -/
theorem exists_heat_H2_limit (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period 3))
    (f : ℕ → C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hd : ∀ n t, t ∈ Ioo 0 T → ∀ i : Fin 4,
      HasDerivAt (fun s => value period (derivativeOperator period 2 i (extendPath T hT (u n) s)))
        (value period (derivativeOperator period 0 i
          (ν • laplacianOperator period 1 (extendPath T hT (u n) t) + extendPath T hT (f n) t))) t)
    (hu : CauchySeq (fun n => (restrictOperator period (by norm_num : 1 ≤ 3)).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (u n)))
    (hf : CauchySeq (fun n => pathLp T hT ((valueOperator period 1).compLeftContinuous ℝ
      (Icc (0 : ℝ) T) (f n)))) :
    ∃ U : TimeLp T (SobolevSpace period 2),
      Filter.Tendsto (fun n => pathLp T hT ((truncateOperator period 2).compLeftContinuous ℝ
        (Icc (0 : ℝ) T) (u n))) Filter.atTop (𝓝 U) :=
  cauchySeq_tendsto_of_complete (heat_H2_cauchy period T hT ν hν u f hd hu hf)

end EulerHeatMaximalCauchy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact bounded-map compatibility for the actual continuous-path to Bochner L² inclusion. -/

noncomputable section

namespace EulerTimeLp

open MeasureTheory Set EulerVolterraConvolution
open scoped Topology ENNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Applying a bounded spatial map commutes exactly with the genuine L² time embedding. -/
theorem pathLp_map (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F) (f : C(Icc (0 : ℝ) T, E)) :
    A.compLpL 2 (timeMeasure T) (pathLp T hT f) =
      pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) := by
  apply Lp.ext
  filter_upwards [A.coeFn_compLpL (pathLp T hT f), pathLp_ae T hT f,
    pathLp_ae T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) f)] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- A strong Bochner limit is identified by the limit of any actual bounded spatial restriction. -/
theorem limit_restriction_eq (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F)
    (f : ℕ → C(Icc (0 : ℝ) T, E)) (g : C(Icc (0 : ℝ) T, F)) (U : TimeLp T E)
    (hf : Filter.Tendsto (fun n => pathLp T hT (f n)) Filter.atTop (𝓝 U))
    (hg : Filter.Tendsto (fun n => A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (f n))
      Filter.atTop (𝓝 g)) :
    A.compLpL 2 (timeMeasure T) U = pathLp T hT g := by
  have hA := (A.compLpL 2 (timeMeasure T)).continuous.continuousAt.tendsto.comp hf
  have hB := pathLp_tendsto T hT _ g hg
  have he : (fun n => A.compLpL 2 (timeMeasure T) (pathLp T hT (f n))) =
      fun n => pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (f n)) :=
    funext (fun n => pathLp_map T hT A (f n))
  change Filter.Tendsto (fun n => A.compLpL 2 (timeMeasure T) (pathLp T hT (f n))) Filter.atTop _ at hA
  rw [he] at hA
  exact tendsto_nhds_unique hA hB

/-- The limiting restriction equality identifies genuine pointwise fields almost everywhere in time. -/
theorem limit_restriction_ae (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F)
    (f : ℕ → C(Icc (0 : ℝ) T, E)) (g : C(Icc (0 : ℝ) T, F)) (U : TimeLp T E)
    (hf : Filter.Tendsto (fun n => pathLp T hT (f n)) Filter.atTop (𝓝 U))
    (hg : Filter.Tendsto (fun n => A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (f n))
      Filter.atTop (𝓝 g)) :
    (fun t => A (U t)) =ᵐ[timeMeasure T] extendPath T hT g := by
  have he := limit_restriction_eq T hT A f g U hf hg
  have hA := A.coeFn_compLpL U
  rw [he] at hA
  exact hA.symm.trans (pathLp_ae T hT g)

end EulerTimeLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine maximal spatial regularity of the actual viscous mild solution, proved by strong Cauchy limits. -/

noncomputable section

namespace EulerHeatMaximalRegularity

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerSobolevLaplacian EulerTimeLp EulerVolterraConvolution EulerRegularizedMildEquation
  EulerHeatMaximalCauchy EulerHeatMaximalEstimate
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual regularized mild solutions are strongly Cauchy in Bochner L² time with two derivatives. -/
theorem regularized_mild_cauchy (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u₀ : SobolevSpace period 1) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period 1 (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period 0 ν hν r (extendPath T hT f (t.val-r))) :
    CauchySeq (fun n => higherTime period T hT (regularizedState period T n u)) := by
  apply heat_H2_cauchy period T hT ν hν (fun n => regularizedState period T n u)
    (fun n => regularizedForcing period T n f)
    (regularizedState_first_time_derivative period T hT ν hν u₀ f u hsol)
  · exact (regularizedState_low_tendsto period T u).cauchySeq
  · exact (pathLp_tendsto T hT _ _ (regularizedForcing_value_tendsto period T f)).cauchySeq

/-- The strong higher-order limit has exactly the original lower-order field almost everywhere in time. -/
theorem regularized_limit_restriction (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period 1)) (U : TimeLp T (SobolevSpace period 2))
    (hU : Filter.Tendsto (fun n => higherTime period T hT (regularizedState period T n u)) Filter.atTop (𝓝 U)) :
    ((fun t => truncateOperator period 1 (U t)) =ᵐ[timeMeasure T] extendPath T hT u) := by
  have hlow := regularizedState_low_tendsto period T u
  have hrestrict : Filter.Tendsto (fun n => (truncateOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      ((truncateOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T) (regularizedState period T n u))) Filter.atTop (𝓝 u) := by
    convert hlow using 1
    funext n
    apply ContinuousMap.ext
    intro t
    apply value_injective period
    rfl
  exact limit_restriction_ae T hT (truncateOperator period 1)
    (fun n => (truncateOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T) (regularizedState period T n u)) u U hU hrestrict

/-- The genuine heat estimate passes to the strong higher-order time limit without weak compactness. -/
theorem regularized_limit_bound (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (f : C(Icc (0 : ℝ) T, SobolevSpace period 0)) (u : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hd : ∀ n t, t ∈ Ioo 0 T → ∀ i : Fin 4,
      HasDerivAt (fun s => value period (derivativeOperator period 2 i (extendPath T hT (regularizedState period T n u) s)))
        (value period (derivativeOperator period 0 i
          (ν • laplacianOperator period 1 (extendPath T hT (regularizedState period T n u) t) +
            extendPath T hT (regularizedForcing period T n f) t))) t)
    (U : TimeLp T (SobolevSpace period 2))
    (hU : Filter.Tendsto (fun n => higherTime period T hT (regularizedState period T n u)) Filter.atTop (𝓝 U)) :
    ‖U‖^2 ≤ (T+4*ν⁻¹)*‖u‖^2 + (ν⁻¹)^2 *
      ‖pathLp T hT ((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T) f)‖^2 := by
  have hlow := regularizedState_low_tendsto period T u
  have hsource := pathLp_tendsto T hT _
    ((valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T) f)
    (regularizedForcing_value_tendsto period T f)
  exact EulerQuadraticCauchy.limit_quadratic_bound
    (fun n => lowerPath period T (regularizedState period T n u))
    (fun n => sourceTime period T hT (regularizedForcing period T n f))
    (fun n => higherTime period T hT (regularizedState period T n u)) u _ U (T+4*ν⁻¹) ((ν⁻¹)^2)
    hlow hsource hU (fun n => heat_time_H2_bound period T hT ν hν
      (regularizedState period T n u) (regularizedForcing period T n f) (hd n))

/-- Completeness of actual H² Bochner space constructs its strong Cauchy limit. -/
theorem exists_H2_time_limit (T : ℝ) (u : ℕ → TimeLp T (SobolevSpace period 2)) (hu : CauchySeq u) :
    ∃ U : TimeLp T (SobolevSpace period 2), Filter.Tendsto u Filter.atTop (𝓝 U) :=
  cauchySeq_tendsto_of_complete hu

/-- Strong completion constructs the higher-order limit of the concrete mild-solution approximations. -/
theorem exists_regularized_mild_limit (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u₀ : SobolevSpace period 1) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period 1 (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period 0 ν hν r (extendPath T hT f (t.val-r))) :
    ∃ U : TimeLp T (SobolevSpace period 2),
      Filter.Tendsto (fun n => higherTime period T hT (regularizedState period T n u)) Filter.atTop (𝓝 U) := by
  have hc : CauchySeq (fun n => higherTime period T hT (regularizedState period T n u)) :=
    regularized_mild_cauchy period T hT ν hν u₀ f u hsol
  exact exists_H2_time_limit period T (fun n => higherTime period T hT (regularizedState period T n u)) hc

/-- The actual viscous mild solution with H¹ values and continuous L² source has two full spatial derivatives in L² time.
The higher-regularity element is constructed in the complete Bochner space and identified with the original field almost everywhere. -/
theorem viscous_mild_maximal_regularity (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u₀ : SobolevSpace period 1) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period 1 (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period 0 ν hν r (extendPath T hT f (t.val-r))) :
    ∃ U : TimeLp T (SobolevSpace period 2),
      ((fun t => truncateOperator period 1 (U t)) =ᵐ[timeMeasure T] extendPath T hT u) ∧
      Filter.Tendsto (fun n => higherTime period T hT (regularizedState period T n u)) Filter.atTop (𝓝 U) := by
  refine (exists_regularized_mild_limit period T hT ν hν u₀ f u hsol).imp ?_
  intro U hU
  exact ⟨regularized_limit_restriction period T hT u U hU, hU⟩

/-- Actual H² spatial representatives exist for almost every time of the genuine H¹ viscous mild solution. -/
theorem viscous_mild_ae_H2 (T : ℝ) (hT : 0 ≤ T) (ν : ℝ) (hν : 0 < ν)
    (u₀ : SobolevSpace period 1) (f : C(Icc (0 : ℝ) T, SobolevSpace period 0))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period 1))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period 1 (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period 0 ν hν r (extendPath T hT f (t.val-r))) :
    ∀ᵐ t ∂timeMeasure T, ∃ v : SobolevSpace period 2, value period v = value period (extendPath T hT u t) := by
  obtain ⟨U, hU, _⟩ := viscous_mild_maximal_regularity period T hT ν hν u₀ f u hsol
  filter_upwards [hU] with t ht
  exact ⟨U t, congrArg (value period) ht⟩

end EulerHeatMaximalRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong time-space completion controlled by genuine finite spatial derivative blocks. -/

noncomputable section

namespace EulerTopBlockTimeNorm

open MeasureTheory Set EulerTimeLp EulerVolterraConvolution
  EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevWordBlocks EulerSobolevTopBlocks
open scoped Topology

/-- Integration preserves a finite quadratic norm comparison between bounded spatial observations. -/
theorem pathLp_quadratic_bound {X Y Z I : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (A : X →L[ℝ] Y) (B : I → X →L[ℝ] Z)
    (hb : ∀ x, ‖x‖^2 ≤ ‖A x‖^2 + ∑ i, ‖B i x‖^2)
    (T : ℝ) (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, X)) :
    ‖pathLp T hT u‖^2 ≤ ‖pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) u)‖^2 +
      ∑ i, ‖pathLp T hT ((B i).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)‖^2 := by
  have hu := extendPath_continuous T hT u
  have hA : Continuous (fun t => ‖A (extendPath T hT u t)‖^2) := (A.continuous.comp hu).norm.pow 2
  have hB : ∀ i, Continuous (fun t => ‖B i (extendPath T hT u t)‖^2) :=
    fun i => ((B i).continuous.comp hu).norm.pow 2
  have hsum : Continuous (fun t => ∑ i, ‖B i (extendPath T hT u t)‖^2) := continuous_finsetSum _ (fun i _ => hB i)
  have h := intervalIntegral.integral_mono_on hT ((hu.norm.pow 2).intervalIntegrable (μ := volume) 0 T)
    ((hA.add hsum).intervalIntegrable (μ := volume) 0 T) (fun t _ => hb (extendPath T hT u t))
  change (∫ t in (0 : ℝ)..T, ‖extendPath T hT u t‖^2) ≤
    ∫ t in (0 : ℝ)..T, ‖A (extendPath T hT u t)‖^2 + ∑ i, ‖B i (extendPath T hT u t)‖^2 at h
  rw [intervalIntegral.integral_add (hA.intervalIntegrable (μ := volume) 0 T)
    (hsum.intervalIntegrable (μ := volume) 0 T),
    intervalIntegral.integral_finsetSum (fun i _ => (hB i).intervalIntegrable (μ := volume) 0 T)] at h
  simp only [pathLp_norm_sq]
  exact h

/-- All actual order-q H² blocks and the lower H^(q+1) norm control the full H^(q+2) time norm. -/
theorem top_blocks_time_norm (period : ℝ) [Fact (0 < period)] (q : ℕ)
    (T : ℝ) (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, SobolevSpace period (2+q))) :
    ‖pathLp T hT u‖^2 ≤
      ‖pathLp T hT ((restrictOperator period (by omega : 1+q ≤ 2+q)).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)‖^2 +
      ∑ w : Fin q → Fin 4, ‖pathLp T hT ((wordBlock period 2 q w).compLeftContinuous ℝ (Icc (0 : ℝ) T) u)‖^2 :=
  pathLp_quadratic_bound _ _ (top_blocks_norm_sq period q) T hT u

end EulerTopBlockTimeNorm
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong Cauchy convergence controlled by finitely many genuine norm observations. -/

namespace EulerQuadraticCauchy

open scoped Topology

/-- A finite family of Cauchy observations controlling squared differences forces a sequence to be Cauchy. -/
theorem cauchy_of_finite_quadratic_bound {X Y Z I : Type*} [Fintype I]
    [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]
    (U : ℕ → X) (F : I → ℕ → Y) (V : ℕ → Z)
    (hu : CauchySeq U) (hf : ∀ i, CauchySeq (F i))
    (hb : ∀ n m, ‖V n-V m‖^2 ≤ ‖U n-U m‖^2 + ∑ i, ‖F i n-F i m‖^2) : CauchySeq V := by
  have hU : Filter.Tendsto (fun p : ℕ×ℕ => ‖U p.1-U p.2‖^2) Filter.atTop (𝓝 0) := by
    have h := (cauchySeq_iff_tendsto_dist_atTop_0.mp hu).pow 2
    simpa only [dist_eq_norm, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h
  have hF : ∀ i, Filter.Tendsto (fun p : ℕ×ℕ => ‖F i p.1-F i p.2‖^2) Filter.atTop (𝓝 0) := by
    intro i
    have h := (cauchySeq_iff_tendsto_dist_atTop_0.mp (hf i)).pow 2
    simpa only [dist_eq_norm, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h
  have hsum : Filter.Tendsto (fun p : ℕ×ℕ => ∑ i, ‖F i p.1-F i p.2‖^2) Filter.atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ (fun i _ => hF i)
  apply cauchySeq_iff_tendsto_dist_atTop_0.mpr
  simp only [dist_eq_norm]
  apply squeeze_zero (fun p : ℕ×ℕ => norm_nonneg (V p.1-V p.2))
    (fun p : ℕ×ℕ => Real.le_sqrt_of_sq_le (hb p.1 p.2))
  simpa only [add_zero, Real.sqrt_zero] using (hU.add hsum).sqrt

end EulerQuadraticCauchy
end EulerChunkUnit

section EulerChunkUnit

/-! Actual strong L²-time completion from finitely many closed derivative blocks. -/

noncomputable section

namespace EulerTopBlockTimeNorm

open MeasureTheory Set EulerTimeLp EulerVolterraConvolution
open scoped Topology

variable {X Y Z I : Type*} [Fintype I]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Bounded spatial observation and actual time embedding preserve subtraction together. -/
theorem mapped_pathLp_sub (T : ℝ) (hT : 0 ≤ T) (A : X →L[ℝ] Y)
    (u v : C(Icc (0 : ℝ) T, X)) :
    pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (u-v)) =
      pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) u) -
      pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v) :=
  (congrArg (pathLp T hT) (map_sub (A.compLeftContinuous ℝ (Icc (0 : ℝ) T)) u v)).trans
    (pathLp_sub T hT _ _)

/-- The integrated genuine spatial block bound also controls time-space differences. -/
theorem pathLp_quadratic_difference (A : X →L[ℝ] Y) (B : I → X →L[ℝ] Z)
    (hb : ∀ x, ‖x‖^2 ≤ ‖A x‖^2 + ∑ i, ‖B i x‖^2)
    (T : ℝ) (hT : 0 ≤ T) (u v : C(Icc (0 : ℝ) T, X)) :
    ‖pathLp T hT u-pathLp T hT v‖^2 ≤
      ‖pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) u) -
        pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) v)‖^2 +
      ∑ i, ‖pathLp T hT ((B i).compLeftContinuous ℝ (Icc (0 : ℝ) T) u) -
        pathLp T hT ((B i).compLeftContinuous ℝ (Icc (0 : ℝ) T) v)‖^2 := by
  have h := pathLp_quadratic_bound A B hb T hT (u-v)
  simp only [pathLp_sub, mapped_pathLp_sub] at h
  exact h

/-- Genuine finite block convergence and lower-order convergence construct strong convergence in the full Bochner Sobolev space. -/
theorem cauchy_pathLp_of_blocks (A : X →L[ℝ] Y) (B : I → X →L[ℝ] Z)
    (hb : ∀ x, ‖x‖^2 ≤ ‖A x‖^2 + ∑ i, ‖B i x‖^2)
    (T : ℝ) (hT : 0 ≤ T) (u : ℕ → C(Icc (0 : ℝ) T, X))
    (hu : CauchySeq (fun n => pathLp T hT (A.compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n))))
    (hf : ∀ i, CauchySeq (fun n => pathLp T hT ((B i).compLeftContinuous ℝ (Icc (0 : ℝ) T) (u n)))) :
    CauchySeq (fun n => pathLp T hT (u n)) := by
  exact EulerQuadraticCauchy.cauchy_of_finite_quadratic_bound _ _ _ hu hf
    (fun n m => pathLp_quadratic_difference A B hb T hT (u n) (u m))

end EulerTopBlockTimeNorm
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual maximal regularity at arbitrary finite Sobolev order via finitely many top derivative equations. -/

noncomputable section

namespace EulerMaximalTopCauchy

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerTimeLp EulerVolterraConvolution EulerMildWordEquation EulerMildTopWord
  EulerRegularizedMildEquation EulerRegularizedTopBlocks EulerHeatMaximalRegularity
  EulerTopBlockTimeNorm EulerSobolevTopBlocks EulerSobolevWordBlocks EulerHeatMaximalCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The top block norm estimate in the original q+1 indexing used by actual mild solutions. -/
theorem top_blocks_norm_sq_original (q : ℕ) (u : SobolevSpace period (2+q)) :
    ‖u‖^2 ≤ ‖restrictOperator period (by omega : q+1 ≤ 2+q) u‖^2 +
      ∑ w : Fin q → Fin 4, ‖wordBlock period 2 q w u‖^2 := by
  have h := top_blocks_norm_sq period q u
  have hr := restrictOperator_bound period (by omega : 1+q ≤ q+1)
    (restrictOperator period (by omega : q+1 ≤ 2+q) u)
  rw [restrictOperator_comp] at hr
  nlinarith [norm_nonneg (restrictOperator period (by omega : 1+q ≤ 2+q) u),
    norm_nonneg (restrictOperator period (by omega : q+1 ≤ 2+q) u)]

/-- Every actual top-word regularization is strongly Cauchy in time with its two full extra spatial derivatives. -/
theorem maximalApproximation_word_cauchy {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r)))
    (w : Fin q → Fin 4) :
    CauchySeq (fun n => pathLp T hT ((wordBlock period 2 q w).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (maximalApproximation period q T n u))) := by
  have h := regularized_mild_cauchy period T hT ν hν
    (boundedWordBlock period 1 q (by omega) w u₀)
    (mapPath period T (boundedWordBlock period 0 q (by omega) w) f)
    (mapPath period T (boundedWordBlock period 1 q (by omega) w) u)
    (top_word_mild period ν hν T hT u₀ f u hsol w)
  simpa only [maximalApproximation_word, higherTime] using h

/-- The genuine full H^(q+2) heat regularizations form a strong Bochner Cauchy sequence, with no assumed derivative bound. -/
theorem maximalApproximation_cauchy {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) :
    CauchySeq (fun n => pathLp T hT (maximalApproximation period q T n u)) := by
  apply cauchy_pathLp_of_blocks (restrictOperator period (by omega : q+1 ≤ 2+q))
    (fun w : Fin q → Fin 4 => wordBlock period 2 q w) (top_blocks_norm_sq_original period q)
    T hT (fun n => maximalApproximation period q T n u)
  · exact (pathLp_tendsto T hT _ u (maximalApproximation_low_tendsto period q T u)).cauchySeq
  · exact maximalApproximation_word_cauchy period ν hν T hT u₀ f u hsol

end EulerMaximalTopCauchy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine all-finite-order maximal regularity for actual viscous cylinder mild solutions. -/

noncomputable section

namespace EulerSobolevMaximalRegularity

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerTimeLp EulerVolterraConvolution EulerRegularizedTopBlocks EulerMaximalTopCauchy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The complete actual Bochner Sobolev space realizes every strong Cauchy sequence. -/
theorem exists_sobolev_time_limit (q : ℕ) (T : ℝ)
    (u : ℕ → TimeLp T (SobolevSpace period (2+q))) (hu : CauchySeq u) :
    ∃ U : TimeLp T (SobolevSpace period (2+q)), Filter.Tendsto u Filter.atTop (𝓝 U) :=
  cauchySeq_tendsto_of_complete hu

/-- Completion supplies the genuine higher-order limit of the actual viscous approximations. -/
theorem exists_maximal_mild_limit {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) :
    ∃ U : TimeLp T (SobolevSpace period (2+q)),
      Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) Filter.atTop (𝓝 U) := by
  have hc : CauchySeq (fun n => pathLp T hT (maximalApproximation period q T n u)) :=
    maximalApproximation_cauchy period ν hν T hT u₀ f u hsol
  exact exists_sobolev_time_limit period q T (fun n => pathLp T hT (maximalApproximation period q T n u)) hc

/-- The actual higher-order limit restricts to the original viscous solution almost everywhere. -/
theorem maximal_limit_restriction {q : ℕ} (T : ℝ) (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) Filter.atTop (𝓝 U)) :
    ((fun t => restrictOperator period (by omega : q+1 ≤ 2+q) (U t)) =ᵐ[timeMeasure T] extendPath T hT u) :=
  limit_restriction_ae T hT (restrictOperator period (by omega : q+1 ≤ 2+q))
    (fun n => maximalApproximation period q T n u) u U hU (maximalApproximation_low_tendsto period q T u)

/-- Actual viscous mild solutions with continuous Hq forcing and H^(q+1) values possess full H^(q+2) regularity in Bochner L² time.
The stronger field is constructed from genuine heat approximations and identified with the original field almost everywhere. -/
theorem viscous_mild_maximal_regularity {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) :
    ∃ U : TimeLp T (SobolevSpace period (2+q)),
      ((fun t => restrictOperator period (by omega : q+1 ≤ 2+q) (U t)) =ᵐ[timeMeasure T] extendPath T hT u) ∧
      Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) Filter.atTop (𝓝 U) := by
  refine (exists_maximal_mild_limit period ν hν T hT u₀ f u hsol).imp ?_
  intro U hU
  exact ⟨maximal_limit_restriction period T hT u U hU, hU⟩

/-- The genuine full higher-order spatial derivatives exist at almost every time of the actual viscous solution. -/
theorem viscous_mild_ae_higher {q : ℕ} (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r))) :
    ∀ᵐ t ∂timeMeasure T, ∃ v : SobolevSpace period (2+q),
      restrictOperator period (by omega : q+1 ≤ 2+q) v = extendPath T hT u t := by
  obtain ⟨U, hU, _⟩ := viscous_mild_maximal_regularity period ν hν T hT u₀ f u hsol
  filter_upwards [hU] with t ht
  exact ⟨U t, ht⟩

end EulerSobolevMaximalRegularity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine strong operator approximation on Bochner L² time spaces. -/

noncomputable section

namespace EulerTimeLp

open MeasureTheory Set
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniformly bounded strong operator approximation converges on every actual Bochner L² time field. -/
theorem strong_operator_timeLp_tendsto (T : ℝ) (A : ℕ → E →L[ℝ] E) (M : ℝ)
    (hA : ∀ n x, ‖A n x‖ ≤ M*‖x‖)
    (hlim : ∀ x, Filter.Tendsto (fun n => A n x) Filter.atTop (𝓝 x))
    (u : TimeLp T E) :
    Filter.Tendsto (fun n => (A n).compLpL 2 (timeMeasure T) u) Filter.atTop (𝓝 u) := by
  let F := fun n t => ‖A n (u t)-u t‖^2
  have hmeas : ∀ n, AEStronglyMeasurable (F n) (timeMeasure T) := by
    intro n
    exact (((A n).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)).sub
      (Lp.aestronglyMeasurable u)).norm.pow 2
  have hi : Integrable (fun t => ‖u t‖^2) (timeMeasure T) :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have hb : ∀ n t, ‖F n t‖ ≤ (M+1)^2*‖u t‖^2 := by
    intro n t
    have hn := (norm_sub_le (A n (u t)) (u t)).trans (add_le_add (hA n (u t)) le_rfl)
    change ‖‖A n (u t)-u t‖^2‖ ≤ _
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (A n (u t)-u t), norm_nonneg (u t)]
  have hl : ∀ t, Filter.Tendsto (fun n => F n t) Filter.atTop (𝓝 (0 : ℝ)) := by
    intro t
    have h := ((hlim (u t)).sub_const (u t)).norm.pow 2
    simpa only [sub_self, norm_zero, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using h
  have hint := tendsto_integral_of_dominated_convergence (fun t => (M+1)^2*‖u t‖^2)
    hmeas (hi.const_mul ((M+1)^2)) (fun n => Filter.Eventually.of_forall (hb n))
    (Filter.Eventually.of_forall hl)
  have he (n : ℕ) : ‖(A n).compLpL 2 (timeMeasure T) u-u‖^2 = ∫ t, F n t ∂timeMeasure T := by
    rw [norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((A n).compLpL 2 (timeMeasure T) u) u,
      (A n).coeFn_compLpL u] with t hs ha
    rw [hs, Pi.sub_apply, ha]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hh : Filter.Tendsto (fun n => ‖(A n).compLpL 2 (timeMeasure T) u-u‖^2) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [he, integral_zero] using hint
  have h := hh.sqrt
  simpa only [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _), Real.sqrt_zero] using h

end EulerTimeLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual continuous-path embedding as a bounded linear time-space map. -/

noncomputable section

namespace EulerTimeLp

open MeasureTheory Set EulerVolterraConvolution
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
/-- The actual continuous-path inclusion preserves addition. -/
theorem pathLp_add (T : ℝ) (hT : 0 ≤ T) (f g : C(Icc (0 : ℝ) T, E)) :
    pathLp T hT (f+g) = pathLp T hT f+pathLp T hT g := by
  apply Lp.ext
  filter_upwards [pathLp_ae T hT (f+g), pathLp_ae T hT f, pathLp_ae T hT g,
    Lp.coeFn_add (pathLp T hT f) (pathLp T hT g)] with t h1 h2 h3 h4
  simp only [Pi.add_apply] at h4
  rw [h1, h4, h2, h3]
  rfl

/-- The actual continuous-path inclusion preserves real scalar multiplication. -/
theorem pathLp_smul (T : ℝ) (hT : 0 ≤ T) (r : ℝ) (f : C(Icc (0 : ℝ) T, E)) :
    pathLp T hT (r • f) = r • pathLp T hT f := by
  apply Lp.ext
  filter_upwards [pathLp_ae T hT (r • f), pathLp_ae T hT f,
    Lp.coeFn_smul r (pathLp T hT f)] with t h1 h2 h3
  simp only [Pi.smul_apply] at h3
  rw [h1, h3, h2]
  rfl

/-- The genuine continuous-path to Bochner L² embedding is a bounded linear map. -/
def pathLpOperator (T : ℝ) (hT : 0 ≤ T) : C(Icc (0 : ℝ) T, E) →L[ℝ] TimeLp T E :=
  ({ toFun := pathLp T hT
     map_add' := pathLp_add T hT
     map_smul' := fun r f => by simpa only [RingHom.id_apply] using pathLp_smul T hT r f } :
      C(Icc (0 : ℝ) T, E) →ₗ[ℝ] TimeLp T E).mkContinuous
    ((measureUnivNNReal (timeMeasure T) : ℝ) ^ (1/2 : ℝ)) (pathLp_bound T hT)

/-- The bounded embedding is exactly the actual L² equivalence class of the path. -/
theorem pathLpOperator_apply (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, E)) :
    pathLpOperator T hT f = pathLp T hT f := rfl

end EulerTimeLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact bounded observations of genuine higher-order Bochner representatives. -/

noncomputable section

namespace EulerTimeLp

open MeasureTheory Set EulerVolterraConvolution

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Composition of actual bounded spatial maps is composition of their genuine Bochner actions. -/
theorem compLpL_comp (T : ℝ) (A : E →L[ℝ] F) (B : F →L[ℝ] G) (u : TimeLp T E) :
    B.compLpL 2 (timeMeasure T) (A.compLpL 2 (timeMeasure T) u) =
      (B.comp A).compLpL 2 (timeMeasure T) u := by
  apply Lp.ext
  filter_upwards [B.coeFn_compLpL (A.compLpL 2 (timeMeasure T) u), A.coeFn_compLpL u,
    (B.comp A).coeFn_compLpL u] with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

/-- A continuous lower-order representative and an actual higher-order time field have identical bounded observations when the operators agree on restriction. -/
theorem observation_time_eq (T : ℝ) (hT : 0 ≤ T) (A : E →L[ℝ] F) (D : F →L[ℝ] G) (W : E →L[ℝ] G)
    (hDA : ∀ x, D (A x) = W x) (u : TimeLp T E) (f : C(Icc (0 : ℝ) T, F))
    (hf : (fun t => A (u t)) =ᵐ[timeMeasure T] extendPath T hT f) :
    pathLp T hT (D.compLeftContinuous ℝ (Icc (0 : ℝ) T) f) = W.compLpL 2 (timeMeasure T) u := by
  apply Lp.ext
  filter_upwards [pathLp_ae T hT (D.compLeftContinuous ℝ (Icc (0 : ℝ) T) f), W.coeFn_compLpL u, hf]
    with t h1 h2 h3
  exact h1.trans (((congrArg D h3.symm).trans (hDA (u t))).trans h2.symm)

end EulerTimeLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! Strong L²-time convergence of actual energy-order regularized state, source, and pressure words. -/

noncomputable section

namespace EulerRegularizedWordTime

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerMildWordEquation EulerMildTopWord EulerRegularizedWordEquation EulerRegularizedTopBlocks
  EulerHeatRegularizedPaths EulerTimeLp EulerVolterraConvolution EulerGaussianCylinderHeat
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual L² cylinder heat approximation converges on every Bochner L² time field. -/
theorem field_heat_timeLp_tendsto (T : ℝ) (u : TimeLp T (LiftL2 period)) :
    Filter.Tendsto (fun n => (cylinderHeat period (regularizerVariance n)).compLpL 2 (timeMeasure T) u)
      Filter.atTop (𝓝 u) := by
  apply strong_operator_timeLp_tendsto T (fun n => cylinderHeat period (regularizerVariance n)) 1
  · intro n x
    simpa only [one_mul] using cylinderHeat_norm_le period (regularizerVariance n) x
  · intro x
    have h := (cylinderHeat_continuous period x).continuousAt.tendsto.comp regularizerVariance_tendsto
    simpa only [cylinderHeat_zero, Function.comp_def] using h

/-- An actual regularized energy-order derivative of a continuous low-order source, as an L² time path. -/
def sourceWordPath {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (T : ℝ) (f : C(Icc (0 : ℝ) T, SobolevSpace period q)) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  ((valueOperator period 2).comp (regularizedWordBlock period hm n w)).compLeftContinuous ℝ (Icc (0 : ℝ) T) f

/-- Source smoothing agrees exactly with heat on a genuinely higher-order Bochner representative, whenever their lower fields agree almost everywhere. -/
theorem sourceWordPath_time_eq {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (F : TimeLp T (SobolevSpace period (q+1)))
    (hF : (fun t => truncateOperator period q (F t)) =ᵐ[timeMeasure T] extendPath T hT f) :
    pathLp T hT (sourceWordPath period hm n w T f) =
      (cylinderHeat period (regularizerVariance n)).compLpL 2 (timeMeasure T)
        ((wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q+1))).compLpL 2 (timeMeasure T) F) := by
  let W := wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q+1))
  let D := (valueOperator period 2).comp (regularizedWordBlock period hm n w)
  have hobs := observation_time_eq T hT (truncateOperator period q) D
    ((cylinderHeat period (regularizerVariance n)).comp W)
    (regularizedWordBlock_value period hm n w) F f hF
  exact hobs.trans (compLpL_comp T W (cylinderHeat period (regularizerVariance n)) F).symm

/-- The actual regularized source words converge strongly at the full energy order using the proved higher time regularity. -/
theorem sourceWordPath_time_tendsto {q m : ℕ} (hm : m ≤ q+1) (w : Fin m → Fin 4)
    (T : ℝ) (hT : 0 ≤ T) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (F : TimeLp T (SobolevSpace period (q+1)))
    (hF : (fun t => truncateOperator period q (F t)) =ᵐ[timeMeasure T] extendPath T hT f) :
    Filter.Tendsto (fun n => pathLp T hT (sourceWordPath period hm n w T f)) Filter.atTop
      (𝓝 ((wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q+1))).compLpL 2 (timeMeasure T) F)) := by
  simpa only [sourceWordPath_time_eq period hm _ w T hT f F hF] using
    field_heat_timeLp_tendsto period T
      ((wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q+1))).compLpL 2 (timeMeasure T) F)

/-- The H¹ restriction of a regularized energy word is literally the corresponding block of the full maximal-regularity approximation. -/
theorem regularizedWordPath_first_eq {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (T : ℝ) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) :
    (truncateOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T) (regularizedWordPath period hm n w T u) =
      (boundedWordBlock period 1 m (by omega : 1+m ≤ 2+q) w).compLeftContinuous ℝ (Icc (0 : ℝ) T)
        (maximalApproximation period q T n u) := by
  apply ContinuousMap.ext
  intro t
  apply value_injective period
  change value period (truncateOperator period 1 (regularizedWordBlock period hm n w (truncateOperator period q (u t)))) =
    value period (boundedWordBlock period 1 m (by omega) w
      (restrictOperator period (by omega : 2+q ≤ q+3) (heatRegularizer period q n (truncateOperator period q (u t)))))
  rw [value_truncateOperator, boundedWordBlock_value]
  change value period (boundedWordBlock period 2 m (by omega) w (heatRegularizer period q n (truncateOperator period q (u t)))) = _
  rw [boundedWordBlock_value]
  rfl

/-- Genuine maximal regularity gives strong H¹ time convergence for every full energy-order derivative word. -/
theorem regularizedWordPath_first_tendsto {q m : ℕ} (hm : m ≤ q+1) (w : Fin m → Fin 4)
    (T : ℝ) (hT : 0 ≤ T) (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (U : TimeLp T (SobolevSpace period (2+q)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) Filter.atTop (𝓝 U)) :
    Filter.Tendsto (fun n => pathLp T hT ((truncateOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (regularizedWordPath period hm n w T u))) Filter.atTop
      (𝓝 ((boundedWordBlock period 1 m (by omega : 1+m ≤ 2+q) w).compLpL 2 (timeMeasure T) U)) := by
  let A := boundedWordBlock period 1 m (by omega : 1+m ≤ 2+q) w
  have h := (A.compLpL 2 (timeMeasure T)).continuous.continuousAt.tendsto.comp hU
  simpa only [regularizedWordPath_first_eq, pathLp_map, Function.comp_def] using h

end EulerRegularizedWordTime
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual bounded time-dependent linear operators on Bochner L² time fields. -/

noncomputable section

namespace EulerTimeLp

open MeasureTheory Set EulerVolterraConvolution
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A continuous compact-time operator path acts on every actual square-integrable time field. -/
theorem timeApply_memLp (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : TimeLp T E) : MemLp (fun t => extendPath T hT A t (u t)) 2 (timeMeasure T) := by
  apply (Lp.memLp u).of_le_mul (c := ‖A‖)
  · exact (continuous_fst.clm_apply continuous_snd).comp_aestronglyMeasurable
      ((extendPath_continuous T hT A).aestronglyMeasurable.prodMk (Lp.aestronglyMeasurable u))
  · exact Filter.Eventually.of_forall fun t =>
      ((extendPath T hT A t).le_opNorm (u t)).trans
        (mul_le_mul_of_nonneg_right (extendPath_norm_le T hT A t) (norm_nonneg (u t)))

/-- The genuine pointwise time-dependent operator action, represented in Bochner L². -/
def timeApply (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : TimeLp T E) : TimeLp T F :=
  (timeApply_memLp T hT A u).toLp (fun t => extendPath T hT A t (u t))

/-- The actual Bochner action has its literal pointwise representative almost everywhere. -/
theorem timeApply_ae (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : TimeLp T E) :
    (timeApply T hT A u : ℝ → F) =ᵐ[timeMeasure T] fun t => extendPath T hT A t (u t) :=
  (timeApply_memLp T hT A u).coeFn_toLp

/-- Actual time-dependent bounded operator application is linear in the time field. -/
def timeApplyLinear (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    TimeLp T E →ₗ[ℝ] TimeLp T F where
  toFun := timeApply T hT A
  map_add' u v := by
    apply Lp.ext
    filter_upwards [timeApply_ae T hT A (u+v), timeApply_ae T hT A u, timeApply_ae T hT A v,
      Lp.coeFn_add u v, Lp.coeFn_add (timeApply T hT A u) (timeApply T hT A v)] with t h1 h2 h3 h4 h5
    simp only [Pi.add_apply] at h4 h5
    rw [h1, h5, h2, h3, h4, map_add]
  map_smul' r u := by
    simp only [RingHom.id_apply]
    apply Lp.ext
    filter_upwards [timeApply_ae T hT A (r • u), timeApply_ae T hT A u,
      Lp.coeFn_smul r u, Lp.coeFn_smul r (timeApply T hT A u)] with t h1 h2 h3 h4
    simp only [Pi.smul_apply] at h3 h4
    rw [h1, h4, h2, h3, map_smul]

/-- The actual time multiplier has the uniform operator-path norm bound. -/
theorem timeApply_bound (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : TimeLp T E) : ‖timeApply T hT A u‖ ≤ ‖A‖*‖u‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [timeApply_ae T hT A u] with t ht
  rw [ht]
  exact ((extendPath T hT A t).le_opNorm (u t)).trans
    (mul_le_mul_of_nonneg_right (extendPath_norm_le T hT A t) (norm_nonneg (u t)))

/-- The bounded actual time multiplier on Bochner L² spaces. -/
def timeMultiplier (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F)) :
    TimeLp T E →L[ℝ] TimeLp T F :=
  (timeApplyLinear T hT A).mkContinuous ‖A‖ (timeApply_bound T hT A)

/-- The continuous linear time multiplier agrees with literal pointwise application. -/
theorem timeMultiplier_ae (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : TimeLp T E) :
    (timeMultiplier T hT A u : ℝ → F) =ᵐ[timeMeasure T] fun t => extendPath T hT A t (u t) :=
  timeApply_ae T hT A u

/-- A continuous path is carried to its actual pointwise operator path by the Bochner multiplier. -/
theorem timeMultiplier_pathLp (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : C(Icc (0 : ℝ) T, E)) :
    timeMultiplier T hT A (pathLp T hT u) =
      pathLp T hT (⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩ : C(Icc (0 : ℝ) T, F)) := by
  apply Lp.ext
  filter_upwards [timeMultiplier_ae T hT A (pathLp T hT u), pathLp_ae T hT u,
    pathLp_ae T hT (⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩ : C(Icc (0 : ℝ) T, F))]
    with t h1 h2 h3
  rw [h1, h2, h3]
  rfl

end EulerTimeLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! Continuous time-path application and its exact Bochner compatibility. -/

noncomputable section

namespace EulerTimeLp

open Set
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The actual pointwise action of a continuous operator path on a continuous field path. -/
def timePathApply (T : ℝ) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, F) :=
  ⟨fun t => A t (u t), A.continuous.clm_apply u.continuous⟩

/-- The actual continuous-path action has exactly its Bochner multiplier value. -/
theorem pathLp_timePathApply (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : C(Icc (0 : ℝ) T, E)) :
    pathLp T hT (timePathApply T A u) = timeMultiplier T hT A (pathLp T hT u) :=
  (timeMultiplier_pathLp T hT A u).symm

/-- Strong L² convergence of actual continuous field paths survives a fixed continuous time-dependent operator. -/
theorem timePathApply_tendsto (T : ℝ) (hT : 0 ≤ T) (A : C(Icc (0 : ℝ) T, E →L[ℝ] F))
    (u : ℕ → C(Icc (0 : ℝ) T, E)) (U : TimeLp T E)
    (hu : Filter.Tendsto (fun n => pathLp T hT (u n)) Filter.atTop (𝓝 U)) :
    Filter.Tendsto (fun n => pathLp T hT (timePathApply T A (u n))) Filter.atTop
      (𝓝 (timeMultiplier T hT A U)) := by
  have h := (timeMultiplier T hT A).continuous.continuousAt.tendsto.comp hu
  simpa only [pathLp_timePathApply, Function.comp_def] using h

end EulerTimeLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine time-continuous transport operators at the H¹→L² metric-energy level. -/

noncomputable section

namespace EulerTransportL2Time

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevMetricTransport
  EulerSobolevL2Product EulerSobolevTransport EulerTimeLp EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- A named local normed-group instance for the actual Sobolev scale. -/
local instance transportL2Group (q : ℕ) : NormedAddCommGroup (SobolevSpace period q) := inferInstance

/-- A named local real normed-space instance for the actual Sobolev scale. -/
local instance transportL2Space (q : ℕ) : NormedSpace ℝ (SobolevSpace period q) := inferInstance

/-- Actual lifted transport as a bounded bilinear map Hq×H¹→L² for q≥3. -/
def transportL2Bilinear {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3) :
    SobolevSpace period q →L[ℝ] SobolevSpace period 1 →L[ℝ] LiftL2 period :=
  ∑ i : Fin 4, (scalarProductBilinear period hq (velocityComponents κ m i)).bilinearComp
    (ContinuousLinearMap.id ℝ (SobolevSpace period q))
    ((valueOperator period 0).comp (derivativeOperator period 0 i))

/-- This actual bilinear map is exactly the transport operator used in the proved metric cancellation. -/
theorem transportL2Bilinear_apply {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3)
    (z : SobolevSpace period q) : transportL2Bilinear period hq κ m z = transportOperator period hq κ m z := by
  apply ContinuousLinearMap.ext
  intro e
  simp only [transportL2Bilinear, sum_apply, ContinuousLinearMap.bilinearComp_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply, transportOperator,
    scalarProductBilinear_apply]

/-- A continuous actual velocity determines the time-continuous H¹→L² transport operator path. -/
def transportL2Path {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3) (T : ℝ)
    (z : C(Icc (0 : ℝ) T, SobolevSpace period q)) :
    C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period) :=
  (transportL2Bilinear period hq κ m).compLeftContinuous ℝ (Icc (0 : ℝ) T) z

/-- The actual transport path has exactly the pointwise metric-energy operator. -/
theorem transportL2Path_apply {q : ℕ} (hq : 3 ≤ q) (κ : ℝ) (m : Vector3) (T : ℝ)
    (z : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : Icc (0 : ℝ) T) :
    transportL2Path period hq κ m T z t = transportOperator period hq κ m (z t) :=
  transportL2Bilinear_apply period hq κ m (z t)

end EulerTransportL2Time
end
end EulerChunkUnit

section EulerChunkUnit

/-! Concrete forcing for the regularized word PDE and its strong energy-order time limit. -/

noncomputable section

namespace EulerRegularizedForcingWord

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevHeat
  EulerMildTopWord EulerRegularizedWordEquation EulerRegularizedWordTime EulerRegularizedTopBlocks
  EulerMetricHeatEnergy EulerTimeLp EulerVolterraConvolution
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The actual transport-pressure forcing in the regularized energy-word PDE. -/
def forcingWordPath {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4) (T : ℝ)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (f p : C(Icc (0 : ℝ) T, SobolevSpace period q)) : C(Icc (0 : ℝ) T, LiftL2 period) :=
  sourceWordPath period hm n w T f +
    timePathApply T A ((truncateOperator period 1).compLeftContinuous ℝ (Icc (0 : ℝ) T)
      (regularizedWordPath period hm n w T u)) + timePathApply T G (sourceWordPath period hm n w T p)

/-- The regularized forcing has its literal source-plus-transport-plus-pressure value. -/
theorem forcingWordPath_apply {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4) (T : ℝ)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (f p : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : Icc (0 : ℝ) T) :
    forcingWordPath period hm n w T A G u f p t =
      value period (regularizedWordBlock period hm n w (f t)) +
      A t (truncateOperator period 1 (regularizedWordPath period hm n w T u t)) +
      G t (value period (regularizedWordBlock period hm n w (p t))) := rfl

/-- The source-plus-transport-plus-pressure definition gives the exact regularized word equation. -/
theorem forcingWordPath_equation {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4) (T ν : ℝ)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (f p : C(Icc (0 : ℝ) T, SobolevSpace period q)) (t : Icc (0 : ℝ) T) :
    (ν • jetLaplacian period (toJet period (regularizedWordPath period hm n w T u t)) +
      value period (regularizedWordBlock period hm n w (f t))) +
      A t (truncateOperator period 1 (regularizedWordPath period hm n w T u t)) +
      G t (value period (regularizedWordBlock period hm n w (p t))) =
    forcingWordPath period hm n w T A G u f p t +
      ν • jetLaplacian period (toJet period (regularizedWordPath period hm n w T u t)) := by
  rw [forcingWordPath_apply]
  abel

/-- The full energy-order regularized word has the actual clamped-path heat derivative at each interior time. -/
theorem regularized_word_hasDerivAt_clamped {q m : ℕ} (hm : m ≤ q+1) (n : ℕ) (w : Fin m → Fin 4)
    (ν : ℝ) (hν : 0 < ν) (T : ℝ) (hT : 0 ≤ T)
    (u₀ : SobolevSpace period (q+1)) (f : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (hsol : ∀ t : Icc (0 : ℝ) T,
      u t = heatOperator period (q+1) (2*ν*t.val).toNNReal u₀ +
        ∫ r in (0 : ℝ)..t.val, heatKernel period q ν hν r (extendPath T hT f (t.val-r)))
    (t : ℝ) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => value period (extendPath T hT (regularizedWordPath period hm n w T u) r))
      (ν • jetLaplacian period (toJet period (extendPath T hT (regularizedWordPath period hm n w T u) t)) +
        extendPath T hT (sourceWordPath period hm n w T f) t) t := by
  have h := regularized_word_hasDerivAt period hm n w ν hν T hT u₀ f u hsol t ht
  change HasDerivAt _ (ν • jetLaplacian period (toJet period
    (regularizedWordPath period hm n w T u (projIcc 0 T hT t))) +
      value period (regularizedWordBlock period hm n w (f (projIcc 0 T hT t)))) t
  rw [projIcc_of_mem hT ⟨ht.1.le, ht.2.le⟩]
  exact h

/-- The literal forcing obtained from full energy-order source, state, and pressure time fields. -/
def forcingWordTime {q m : ℕ} (hm : m ≤ q+1) (w : Fin m → Fin 4) (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (U : TimeLp T (SobolevSpace period (2+q))) (F P : TimeLp T (SobolevSpace period (q+1))) :
    TimeLp T (LiftL2 period) :=
  (wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q+1))).compLpL 2 (timeMeasure T) F +
    timeMultiplier T hT A ((boundedWordBlock period 1 m (by omega : 1+m ≤ 2+q) w).compLpL 2 (timeMeasure T) U) +
    timeMultiplier T hT G ((wordOperator period (⟨⟨m, Nat.lt_succ_of_le hm⟩, w⟩ : SobolevWord (q+1))).compLpL 2 (timeMeasure T) P)

/-- The concrete regularized PDE forcing converges strongly at the full energy order by maximal regularity and the actual higher-order source/pressure representatives. -/
theorem forcingWordPath_time_tendsto {q m : ℕ} (hm : m ≤ q+1) (w : Fin m → Fin 4)
    (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (f p : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (U : TimeLp T (SobolevSpace period (2+q))) (F P : TimeLp T (SobolevSpace period (q+1)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) Filter.atTop (𝓝 U))
    (hF : (fun t => truncateOperator period q (F t)) =ᵐ[timeMeasure T] extendPath T hT f)
    (hP : (fun t => truncateOperator period q (P t)) =ᵐ[timeMeasure T] extendPath T hT p) :
    Filter.Tendsto (fun n => pathLp T hT (forcingWordPath period hm n w T A G u f p)) Filter.atTop
      (𝓝 (forcingWordTime period hm w T hT A G U F P)) := by
  have hs := sourceWordPath_time_tendsto period hm w T hT f F hF
  have ht := timePathApply_tendsto T hT A _ _ (regularizedWordPath_first_tendsto period hm w T hT u U hU)
  have hp := timePathApply_tendsto T hT G _ _ (sourceWordPath_time_tendsto period hm w T hT p P hP)
  have h := (hs.add ht).add hp
  simpa only [forcingWordPath, pathLp_add, forcingWordTime] using h

end EulerRegularizedForcingWord
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual finite families of continuous and Bochner time fields, with exact norm-topology compatibility. -/

noncomputable section

namespace EulerTimeFamily

open MeasureTheory Set EulerTimeLp EulerVolterraConvolution
open scoped Topology

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A finite family of continuous time paths as the actual continuous family-valued path. -/
def familyPath (T : ℝ) (u : I → C(Icc (0 : ℝ) T, E)) : C(Icc (0 : ℝ) T, I → E) :=
  ⟨fun t i => u i t, continuous_pi (fun i => (u i).continuous)⟩

omit [Fintype I] [NormedSpace ℝ E] in
/-- Bundling actual finite continuous paths is continuous in their uniform topologies. -/
theorem familyPath_continuous (T : ℝ) : Continuous (familyPath (I := I) (E := E) T) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  exact continuous_eval.comp (((continuous_apply i).comp continuous_fst).prodMk continuous_snd)

omit [Fintype I] [NormedSpace ℝ E] in
/-- Componentwise uniform path convergence gives uniform convergence of the actual finite family. -/
theorem familyPath_tendsto (T : ℝ) (u : ℕ → I → C(Icc (0 : ℝ) T, E))
    (v : I → C(Icc (0 : ℝ) T, E))
    (hu : ∀ i, Filter.Tendsto (fun n => u n i) Filter.atTop (𝓝 (v i))) :
    Filter.Tendsto (fun n => familyPath T (u n)) Filter.atTop (𝓝 (familyPath T v)) :=
  (familyPath_continuous T).continuousAt.tendsto.comp (tendsto_pi_nhds.mpr hu)

/-- A finite family of actual Bochner fields, constructed by the genuine bounded coordinate injections. -/
def familyTime (T : ℝ) (u : I → TimeLp T E) : TimeLp T (I → E) := by
  classical
  exact ∑ i, (ContinuousLinearMap.single ℝ (fun _ : I => E) i).compLpL 2 (timeMeasure T) (u i)

/-- The Bochner finite-family construction has exactly the componentwise representative almost everywhere. -/
theorem familyTime_ae (T : ℝ) (u : I → TimeLp T E) :
    (familyTime T u : ℝ → I → E) =ᵐ[timeMeasure T] fun t i => u i t := by
  classical
  have hi (i : I) := (ContinuousLinearMap.single ℝ (fun _ : I => E) i).coeFn_compLpL (u i)
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset I)
    (fun i => (ContinuousLinearMap.single ℝ (fun _ : I => E) i).compLpL 2 (timeMeasure T) (u i)),
    ae_all_iff.mpr hi] with t ht hh
  rw [familyTime, ht]
  calc
    _ = ∑ i : I, Pi.single i (u i t) := Finset.sum_congr rfl (fun i _ => hh i)
    _ = _ := Finset.univ_sum_single _

/-- Strong convergence of each actual component gives strong convergence of the full finite Bochner family. -/
theorem familyTime_tendsto (T : ℝ) (u : ℕ → I → TimeLp T E) (v : I → TimeLp T E)
    (hu : ∀ i, Filter.Tendsto (fun n => u n i) Filter.atTop (𝓝 (v i))) :
    Filter.Tendsto (fun n => familyTime T (u n)) Filter.atTop (𝓝 (familyTime T v)) := by
  classical
  exact tendsto_finsetSum Finset.univ (fun i _ =>
    ((ContinuousLinearMap.single ℝ (fun _ : I => E) i).compLpL 2 (timeMeasure T)).continuous.continuousAt.tendsto.comp (hu i))

/-- Bundling continuous paths and passing to genuine Bochner classes commute exactly. -/
theorem familyTime_pathLp (T : ℝ) (hT : 0 ≤ T) (u : I → C(Icc (0 : ℝ) T, E)) :
    familyTime T (fun i => pathLp T hT (u i)) = pathLp T hT (familyPath T u) := by
  apply Lp.ext
  filter_upwards [familyTime_ae T (fun i => pathLp T hT (u i)),
    ae_all_iff.mpr (fun i => pathLp_ae T hT (u i)), pathLp_ae T hT (familyPath T u)] with t h1 h2 h3
  rw [h1, h3]
  exact funext (fun i => h2 i)

end EulerTimeFamily
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform convergence of actual finite metric energies along continuous Hilbert-space paths. -/

noncomputable section

namespace EulerMetricPathConvergence

open MeasureTheory Set EulerFiniteMetricEnergy EulerWeightedCylinderEnergy EulerPacketWeights
  EulerVolterraConvolution EulerTimeLp
open scoped Topology

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A finite family metric norm is continuous jointly in its actual bounded metric and field. -/
theorem familyMetricNorm_continuous :
    Continuous (fun p : (H →L[ℝ] H) × (I → H) => familyMetricNorm p.1 p.2) := by
  unfold familyMetricNorm familyEnergy
  apply Continuous.sqrt
  apply continuous_finsetSum
  intro i _
  exact (continuous_fst.clm_apply ((continuous_apply i).comp continuous_snd)).inner
    ((continuous_apply i).comp continuous_snd)

/-- The actual finite-family metric norm along a continuous time path. -/
def metricPath (T : ℝ) (K : C(Icc (0 : ℝ) T, H →L[ℝ] H))
    (u : C(Icc (0 : ℝ) T, I → H)) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t => familyMetricNorm (K t) (u t),
    familyMetricNorm_continuous.comp (K.continuous.prodMk u.continuous)⟩

/-- The actual metric-root path depends continuously on the field path in the uniform topology. -/
theorem metricPath_continuous (T : ℝ) (K : C(Icc (0 : ℝ) T, H →L[ℝ] H)) :
    Continuous (fun u : C(Icc (0 : ℝ) T, I → H) => metricPath T K u) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact familyMetricNorm_continuous.comp
    ((K.continuous.comp continuous_snd).prodMk continuous_eval)

/-- Strong uniform field convergence gives uniform convergence of the actual square-root metric energy, including zeros. -/
theorem metricPath_tendsto (T : ℝ) (K : C(Icc (0 : ℝ) T, H →L[ℝ] H))
    (u : ℕ → C(Icc (0 : ℝ) T, I → H)) (v : C(Icc (0 : ℝ) T, I → H))
    (hu : Filter.Tendsto u Filter.atTop (𝓝 v)) :
    Filter.Tendsto (fun n => metricPath T K (u n)) Filter.atTop (𝓝 (metricPath T K v)) :=
  (metricPath_continuous T K).continuousAt.tendsto.comp hu

/-- A finite weighted sum of actual metric-root paths. -/
def weightedMetricPath {A : Type*} [Fintype A] (T : ℝ)
    (w : A → C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, H →L[ℝ] H))
    (u : A → C(Icc (0 : ℝ) T, I → H)) : C(Icc (0 : ℝ) T, ℝ) :=
  ∑ i, w i * metricPath T K (u i)

/-- A bundled finite metric path evaluates to its literal weighted metric-root sum. -/
theorem weightedMetricPath_apply {A : Type*} [Fintype A] (T : ℝ)
    (w : A → C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, H →L[ℝ] H))
    (u : A → C(Icc (0 : ℝ) T, I → H)) (t : Icc (0 : ℝ) T) :
    weightedMetricPath T w K u t = ∑ i, w i t * familyMetricNorm (K t) (u i t) := by
  simp only [weightedMetricPath, ContinuousMap.sum_apply, ContinuousMap.mul_apply, metricPath, ContinuousMap.coe_mk]

/-- Every finite Gevrey metric sum passes uniformly through actual strong field approximations. -/
theorem weightedMetricPath_tendsto {A : Type*} [Fintype A] (T : ℝ)
    (w : A → C(Icc (0 : ℝ) T, ℝ)) (K : C(Icc (0 : ℝ) T, H →L[ℝ] H))
    (u : ℕ → A → C(Icc (0 : ℝ) T, I → H)) (v : A → C(Icc (0 : ℝ) T, I → H))
    (hu : ∀ i, Filter.Tendsto (fun n => u n i) Filter.atTop (𝓝 (v i))) :
    Filter.Tendsto (fun n => weightedMetricPath T w K (u n)) Filter.atTop
      (𝓝 (weightedMetricPath T w K v)) := by
  exact tendsto_finsetSum Finset.univ (fun i _ =>
    (metricPath_tendsto T K (fun n => u n i) (v i) (hu i)).const_mul (w i))

end EulerMetricPathConvergence
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual L²-time convergence of finite Hilbert forcing norms. -/

noncomputable section

namespace EulerFamilyNormTime

open MeasureTheory InnerProductSpace EulerTimeLp EulerFiniteMetricEnergy
open scoped Topology

variable {I H : Type*} [Fintype I] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- The ordinary finite family as its genuine Hilbert-sum norm model. -/
def familyHilbertMap : (I → H) →L[ℝ] PiLp 2 (fun _ : I => H) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : I => H)).symm.toContinuousLinearMap

/-- The actual root of the sum of squares equals the genuine finite L²-product norm. -/
theorem familyNorm_eq_piLp (u : I → H) : familyNorm u = ‖familyHilbertMap u‖ := by
  rw [PiLp.norm_eq_of_L2]
  rfl

/-- The finite forcing norm is Lipschitz, with a fixed base-cardinality constant. -/
theorem familyNorm_lipschitz : LipschitzWith ‖(familyHilbertMap : (I → H) →L[ℝ] PiLp 2 (fun _ : I => H))‖₊
    (familyNorm : (I → H) → ℝ) := by
  have h := lipschitzWith_one_norm.comp (familyHilbertMap : (I → H) →L[ℝ] PiLp 2 (fun _ : I => H)).lipschitz
  simpa only [one_mul, Function.comp_def, ← familyNorm_eq_piLp] using h

/-- The actual scalar finite-family norm represented in Bochner L² time. -/
def familyNormTime (T : ℝ) (u : TimeLp T (I → H)) : TimeLp T ℝ :=
  familyNorm_lipschitz.compLp (by simp [familyNorm, familySquaredNorm]) u

/-- This scalar Bochner element is the literal family forcing norm almost everywhere. -/
theorem familyNormTime_ae (T : ℝ) (u : TimeLp T (I → H)) :
    (familyNormTime T u : ℝ → ℝ) =ᵐ[timeMeasure T] fun t => familyNorm (u t) :=
  familyNorm_lipschitz.coeFn_compLp (by simp [familyNorm, familySquaredNorm]) u

/-- Strong L²-time forcing convergence gives strong convergence of its actual finite-family norm. -/
theorem familyNormTime_tendsto (T : ℝ) (u : ℕ → TimeLp T (I → H)) (v : TimeLp T (I → H))
    (hu : Filter.Tendsto u Filter.atTop (𝓝 v)) :
    Filter.Tendsto (fun n => familyNormTime T (u n)) Filter.atTop (𝓝 (familyNormTime T v)) :=
  (familyNorm_lipschitz.continuous_compLp (by simp [familyNorm, familySquaredNorm])).continuousAt.tendsto.comp hu

/-- Weighted time integrals of actual family forcing norms pass through strong L² approximations. -/
theorem integral_familyNorm_tendsto (T : ℝ) (a : TimeLp T ℝ)
    (u : ℕ → TimeLp T (I → H)) (v : TimeLp T (I → H))
    (hu : Filter.Tendsto u Filter.atTop (𝓝 v)) :
    Filter.Tendsto (fun n => ∫ t, a t * familyNorm (u n t) ∂timeMeasure T) Filter.atTop
      (𝓝 (∫ t, a t * familyNorm (v t) ∂timeMeasure T)) := by
  have he (f : TimeLp T (I → H)) : ⟪a, familyNormTime T f⟫_ℝ =
      ∫ t, a t * familyNorm (f t) ∂timeMeasure T := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [familyNormTime_ae T f] with t ht
    rw [ht]
    simp [RCLike.inner_apply, mul_comm]
  have h : Filter.Tendsto (fun n => ⟪a, familyNormTime T (u n)⟫_ℝ) Filter.atTop (𝓝 ⟪a, familyNormTime T v⟫_ℝ) :=
    Filter.Tendsto.inner tendsto_const_nhds (familyNormTime_tendsto T u v hu)
  simpa only [he] using h

end EulerFamilyNormTime
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual finite weighted forcing norms in the Bochner time space. -/

noncomputable section

namespace EulerWeightedForcingTime

open MeasureTheory Set EulerTimeLp EulerVolterraConvolution EulerFamilyNormTime EulerFiniteMetricEnergy
open scoped Topology

variable {A I H : Type*} [Fintype A] [Fintype I] [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Multiplication by a continuous scalar time weight as a genuine Bochner operator. -/
def scalarTimeMultiplier (T : ℝ) (hT : 0 ≤ T) (w : C(Icc (0 : ℝ) T, ℝ)) : TimeLp T ℝ →L[ℝ] TimeLp T ℝ :=
  timeMultiplier T hT (⟨fun t => w t • ContinuousLinearMap.id ℝ ℝ,
    w.continuous.smul continuous_const⟩ : C(Icc (0 : ℝ) T, ℝ →L[ℝ] ℝ))

/-- The actual scalar multiplier has its literal weighted representative. -/
theorem scalarTimeMultiplier_ae (T : ℝ) (hT : 0 ≤ T) (w : C(Icc (0 : ℝ) T, ℝ)) (u : TimeLp T ℝ) :
    (scalarTimeMultiplier T hT w u : ℝ → ℝ) =ᵐ[timeMeasure T] fun t => extendPath T hT w t * u t := by
  exact timeMultiplier_ae T hT
    (⟨fun t => w t • ContinuousLinearMap.id ℝ ℝ, w.continuous.smul continuous_const⟩ :
      C(Icc (0 : ℝ) T, ℝ →L[ℝ] ℝ)) u

/-- The genuine finite weighted sum of actual forcing norms represented in L² time. -/
def weightedForcingTime (T : ℝ) (hT : 0 ≤ T) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → TimeLp T (I → H)) : TimeLp T ℝ :=
  ∑ i, scalarTimeMultiplier T hT (w i) (familyNormTime T (F i))

/-- The actual Bochner forcing sum is the literal finite weighted family norm almost everywhere. -/
theorem weightedForcingTime_ae (T : ℝ) (hT : 0 ≤ T) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → TimeLp T (I → H)) :
    (weightedForcingTime T hT w F : ℝ → ℝ) =ᵐ[timeMeasure T]
      fun t => ∑ i, extendPath T hT (w i) t * familyNorm (F i t) := by
  have hsingle (i : A) :
      (scalarTimeMultiplier T hT (w i) (familyNormTime T (F i)) : ℝ → ℝ) =ᵐ[timeMeasure T]
        fun t => extendPath T hT (w i) t * familyNorm (F i t) := by
    filter_upwards [scalarTimeMultiplier_ae T hT (w i) (familyNormTime T (F i)), familyNormTime_ae T (F i)]
      with t h1 h2
    rw [h1, h2]
  filter_upwards [Lp.coeFn_fun_finsetSum (Finset.univ : Finset A)
    (fun i => scalarTimeMultiplier T hT (w i) (familyNormTime T (F i))), ae_all_iff.mpr hsingle]
    with t ht hh
  rw [weightedForcingTime, ht]
  exact Finset.sum_congr rfl (fun i _ => hh i)

/-- Actual finite weighted forcing sums converge strongly with the actual L² forcing fields. -/
theorem weightedForcingTime_tendsto (T : ℝ) (hT : 0 ≤ T) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : ℕ → A → TimeLp T (I → H)) (f : A → TimeLp T (I → H))
    (hF : ∀ i, Filter.Tendsto (fun n => F n i) Filter.atTop (𝓝 (f i))) :
    Filter.Tendsto (fun n => weightedForcingTime T hT w (F n)) Filter.atTop
      (𝓝 (weightedForcingTime T hT w f)) := by
  exact tendsto_finsetSum Finset.univ (fun i _ =>
    (scalarTimeMultiplier T hT (w i)).continuous.continuousAt.tendsto.comp
      (familyNormTime_tendsto T (fun n => F n i) (f i) (hF i)))

/-- The literal weighted forcing norm along continuous time paths. -/
def weightedForcingPath (T : ℝ) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → C(Icc (0 : ℝ) T, I → H)) : C(Icc (0 : ℝ) T, ℝ) :=
  ∑ i, w i * ⟨fun t => familyNorm (F i t), familyNorm_lipschitz.continuous.comp (F i).continuous⟩

/-- The bundled weighted forcing path evaluates to its literal finite norm sum. -/
theorem weightedForcingPath_apply (T : ℝ) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → C(Icc (0 : ℝ) T, I → H)) (t : Icc (0 : ℝ) T) :
    weightedForcingPath T w F t = ∑ i, w i t * familyNorm (F i t) := by
  simp only [weightedForcingPath, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk]

/-- Continuous forcing paths have exactly the same weighted norm in the genuine Bochner construction. -/
theorem weightedForcingTime_pathLp (T : ℝ) (hT : 0 ≤ T) (w : A → C(Icc (0 : ℝ) T, ℝ))
    (F : A → C(Icc (0 : ℝ) T, I → H)) :
    weightedForcingTime T hT w (fun i => pathLp T hT (F i)) = pathLp T hT (weightedForcingPath T w F) := by
  apply Lp.ext
  filter_upwards [weightedForcingTime_ae T hT w (fun i => pathLp T hT (F i)),
    ae_all_iff.mpr (fun i => pathLp_ae T hT (F i)), pathLp_ae T hT (weightedForcingPath T w F)]
    with t h1 h2 h3
  rw [h1, h3]
  change (∑ i, extendPath T hT (w i) t * familyNorm (pathLp T hT (F i) t)) =
    weightedForcingPath T w F (projIcc 0 T hT t)
  rw [weightedForcingPath_apply]
  exact Finset.sum_congr rfl (fun i _ => congrArg (fun x => extendPath T hT (w i) t * familyNorm x) (h2 i))

end EulerWeightedForcingTime
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual integral pairings and their strong limits for metric energy passage. -/

noncomputable section

namespace EulerTimeLpPairing

open MeasureTheory Set InnerProductSpace EulerTimeLp EulerVolterraConvolution
open scoped Topology

/-- The actual scalar Bochner inner product is the integral of the literal product. -/
theorem inner_eq_integral (T : ℝ) (a b : TimeLp T ℝ) :
    ⟪a, b⟫_ℝ = ∫ t, a t*b t ∂timeMeasure T := by
  rw [L2.inner_def]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun t => by simp [RCLike.inner_apply, mul_comm]

/-- Continuous-path Bochner pairings equal the ordinary interval integral. -/
theorem path_inner_eq_integral (T : ℝ) (hT : 0 ≤ T) (a b : C(Icc (0 : ℝ) T, ℝ)) :
    ⟪pathLp T hT a, pathLp T hT b⟫_ℝ =
      ∫ t in (0 : ℝ)..T, extendPath T hT a t * extendPath T hT b t := by
  rw [inner_eq_integral]
  have he : (∫ t, pathLp T hT a t*pathLp T hT b t ∂timeMeasure T) =
      ∫ t in Icc 0 T, extendPath T hT a t * extendPath T hT b t := by
    apply integral_congr_ae
    filter_upwards [pathLp_ae T hT a, pathLp_ae T hT b] with t h1 h2
    rw [h1, h2]
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]

/-- Signed integral coefficients pass continuously through uniform scalar energy convergence. -/
theorem integral_product_path_tendsto (T : ℝ) (hT : 0 ≤ T) (a : C(Icc (0 : ℝ) T, ℝ))
    (f : ℕ → C(Icc (0 : ℝ) T, ℝ)) (g : C(Icc (0 : ℝ) T, ℝ))
    (hf : Filter.Tendsto f Filter.atTop (𝓝 g)) :
    Filter.Tendsto (fun n => ∫ t in (0 : ℝ)..T, extendPath T hT a t * extendPath T hT (f n) t)
      Filter.atTop (𝓝 (∫ t in (0 : ℝ)..T, extendPath T hT a t * extendPath T hT g t)) := by
  have h : Filter.Tendsto (fun n => ⟪pathLp T hT a, pathLp T hT (f n)⟫_ℝ) Filter.atTop
      (𝓝 ⟪pathLp T hT a, pathLp T hT g⟫_ℝ) :=
    Filter.Tendsto.inner tendsto_const_nhds (pathLp_tendsto T hT f g hf)
  simpa only [path_inner_eq_integral] using h

/-- Strong Bochner convergence passes signed scalar weighted integrals to their actual limit. -/
theorem integral_product_timeLp_tendsto (T : ℝ) (a : TimeLp T ℝ)
    (f : ℕ → TimeLp T ℝ) (g : TimeLp T ℝ)
    (hf : Filter.Tendsto f Filter.atTop (𝓝 g)) :
    Filter.Tendsto (fun n => ∫ t, a t*f n t ∂timeMeasure T) Filter.atTop
      (𝓝 (∫ t, a t*g t ∂timeMeasure T)) := by
  have h : Filter.Tendsto (fun n => ⟪a, f n⟫_ℝ) Filter.atTop (𝓝 ⟪a, g⟫_ℝ) :=
    Filter.Tendsto.inner tendsto_const_nhds hf
  simpa only [inner_eq_integral] using h

/-- Three continuous weighted scalar paths have the literal additive interval integral. -/
theorem integral_three_paths (T : ℝ) (hT : 0 ≤ T)
    (a b c x y f : C(Icc (0 : ℝ) T, ℝ)) :
    (∫ t in (0 : ℝ)..T, extendPath T hT a t * extendPath T hT x t +
      extendPath T hT b t * extendPath T hT y t + extendPath T hT c t * extendPath T hT f t) =
      (∫ t in (0 : ℝ)..T, extendPath T hT a t * extendPath T hT x t) +
      (∫ t in (0 : ℝ)..T, extendPath T hT b t * extendPath T hT y t) +
      ∫ t in (0 : ℝ)..T, extendPath T hT c t * extendPath T hT f t := by
  have ha := ((extendPath_continuous T hT a).mul (extendPath_continuous T hT x)).intervalIntegrable (μ := volume) 0 T
  have hb := ((extendPath_continuous T hT b).mul (extendPath_continuous T hT y)).intervalIntegrable (μ := volume) 0 T
  have hc := ((extendPath_continuous T hT c).mul (extendPath_continuous T hT f)).intervalIntegrable (μ := volume) 0 T
  change IntervalIntegrable (fun t => extendPath T hT a t * extendPath T hT x t) volume 0 T at ha
  change IntervalIntegrable (fun t => extendPath T hT b t * extendPath T hT y t) volume 0 T at hb
  change IntervalIntegrable (fun t => extendPath T hT c t * extendPath T hT f t) volume 0 T at hc
  rw [intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb]

/-- An actual integral energy inequality survives uniform state convergence and strong L² forcing convergence, with the signed loss term unchanged. -/
theorem integral_energy_limit (T : ℝ) (hT : 0 ≤ T)
    (a b : C(Icc (0 : ℝ) T, ℝ)) (c : TimeLp T ℝ)
    (X Y : ℕ → C(Icc (0 : ℝ) T, ℝ)) (F : ℕ → TimeLp T ℝ)
    (x y : C(Icc (0 : ℝ) T, ℝ)) (f : TimeLp T ℝ)
    (hX : Filter.Tendsto X Filter.atTop (𝓝 x)) (hY : Filter.Tendsto Y Filter.atTop (𝓝 y))
    (hF : Filter.Tendsto F Filter.atTop (𝓝 f))
    (henergy : ∀ n, X n ⟨T, hT, le_rfl⟩ - X n ⟨0, le_rfl, hT⟩ ≤
      (∫ t in (0 : ℝ)..T, extendPath T hT a t * extendPath T hT (X n) t) +
      (∫ t in (0 : ℝ)..T, extendPath T hT b t * extendPath T hT (Y n) t) +
      ∫ t, c t * F n t ∂timeMeasure T) :
    x ⟨T, hT, le_rfl⟩ - x ⟨0, le_rfl, hT⟩ ≤
      (∫ t in (0 : ℝ)..T, extendPath T hT a t * extendPath T hT x t) +
      (∫ t in (0 : ℝ)..T, extendPath T hT b t * extendPath T hT y t) +
      ∫ t, c t * f t ∂timeMeasure T := by
  have ht := (continuous_eval_const (⟨T, hT, le_rfl⟩ : Icc (0 : ℝ) T)).continuousAt.tendsto.comp hX
  have h0 := (continuous_eval_const (⟨0, le_rfl, hT⟩ : Icc (0 : ℝ) T)).continuousAt.tendsto.comp hX
  exact le_of_tendsto_of_tendsto' (ht.sub h0)
    (((integral_product_path_tendsto T hT a X x hX).add
      (integral_product_path_tendsto T hT b Y y hY)).add
      (integral_product_timeLp_tendsto T c F f hF)) henergy

end EulerTimeLpPairing
end
end EulerChunkUnit

section EulerChunkUnit

/-! Finite-family viscous metric energy for actual finite Sobolev solutions. -/

noncomputable section

namespace EulerSobolevViscousEnergy

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerLiftedPressure
  EulerSpatialSobolevInverse EulerCylinderSobolev EulerCylinderSobolevSpace
  EulerMetricHeatEnergy EulerFiniteMetricEnergy EulerCylinderViscousEnergy EulerSobolevMetricTransport
open scoped ContDiff ENNReal NNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The genuine finite-word viscous metric estimate for H² fields and an Hq advecting velocity, q≥3.
No classical smooth representative of the evolving fields is required. -/
theorem finite_sobolev_viscous_energy {ι : Type*} [Fintype ι] {q : ℕ} (hq : 3 ≤ q)
    (κ : ℝ) (m : Vector3) (K : ℝ → SmoothCoefficient period) (G : SmoothCoefficient period)
    (e : ι → ℝ → SobolevSpace period 2) (t δ c ν : ℝ)
    (K' : LiftL2 period →L[ℝ] LiftL2 period)
    (e' p forcing : ι → LiftL2 period) (z : SobolevSpace period q)
    (hδ : 0 < δ) (hc : 0 < c) (hν : 0 ≤ ν)
    (hKt : HasDerivAt (fun s => (K s).operator) K' t)
    (het : ∀ i, HasDerivAt (fun s => value period (e i s)) (e' i) t)
    (hsym : ∀ x v w, ⟪(K t).coefficient x v, w⟫_ℝ = ⟪v, (K t).coefficient x w⟫_ℝ)
    (hpos : ∀ x v, c ^ 2 * ‖v‖ ^ 2 ≤ ⟪(K t).coefficient x v, v⟫_ℝ)
    (hKG : ∀ x v, (K t).coefficient x (G.coefficient x v) = v)
    (hediv : ∀ i, value period (e i t) ∈ divergenceFreeSpace period κ m)
    (hp : ∀ i, p i ∈ gradientSpace period κ m)
    (hz : value period z ∈ divergenceFreeSpace period κ m) (B : ℝ≥0)
    (hzB : ∀ᵐ x ∂liftMeasure period, ‖value period z x‖ ≤ B)
    (heq : ∀ i, e' i + transportOperator period hq κ m z (restrictOperator period (by norm_num : 1 ≤ 2) (e i t)) +
      G.operator (p i) = forcing i + ν • jetLaplacian period (toJet period (e i t))) :
    deriv (fun s => √(familyEnergy (K s).operator (fun i => value period (e i s)) + δ ^ 2)) t ≤
      ((‖K'‖ + 2 * transportEnergyConstant period (K t) κ m B +
          2 * ν * heatEnergyConstant period (K t) c) / (2 * c ^ 2)) *
        √(familyEnergy (K t).operator (fun i => value period (e i t)) + δ ^ 2) +
      (((K t).bound : ℝ) / c) * familyNorm forcing := by
  let β := transportEnergyConstant period (K t) κ m B
  let C := heatEnergyConstant period (K t) c
  have hβ : 0 ≤ β := by dsimp [β, transportEnergyConstant]; positivity
  have hC : 0 ≤ C := by dsimp [C, heatEnergyConstant]; positivity
  have hcoer : ∀ u, c ^ 2 * ‖u‖ ^ 2 ≤ ⟪(K t).operator u, u⟫_ℝ :=
    coefficientOperator_coercive (K t).coefficient (K t).measurable
      (K t).bound (K t).norm_bound (c ^ 2) hpos
  have hsymL : ∀ v w, ⟪(K t).operator v, w⟫_ℝ = ⟪v, (K t).operator w⟫_ℝ :=
    coefficientOperator_inner_swap (K t).coefficient (K t).measurable
      (K t).bound (K t).norm_bound hsym
  have hpL (i : ι) : ⟪(K t).operator (value period (e i t)), G.operator (p i)⟫_ℝ = 0 :=
    metric_pressure_cancellation period κ m (K t).coefficient G.coefficient
      (K t).measurable G.measurable (K t).bound G.bound (K t).norm_bound G.norm_bound
      hsym hKG (hediv i) (hp i)
  have htL (i : ι) : |⟪(K t).operator (value period (e i t)),
      transportOperator period hq κ m z (restrictOperator period (by norm_num : 1 ≤ 2) (e i t))⟫_ℝ| ≤
      β * ‖value period (e i t)‖ ^ 2 :=
    metric_transport_bound period hq κ m (K t) z (restrictOperator period (by norm_num : 1 ≤ 2) (e i t))
      hsym hz B hzB
  have hheat (i : ι) : ⟪(K t).operator (value period (e i t)), jetLaplacian period (toJet period (e i t))⟫_ℝ ≤
      C * ‖value period (e i t)‖ ^ 2 := by
    have h := metric_heat_bound period (K t) (value period (e i t)) (toJet period (e i t)) c hc hpos
    have hd : 0 ≤ ∑ j : Fin 4, ‖(toJet period (e i t)).word (fun _ : Fin 1 => j)‖ ^ 2 :=
      Finset.sum_nonneg (fun j _ => sq_nonneg _)
    dsimp [C, heatEnergyConstant]
    nlinarith [sq_nonneg c]
  have h := family_regularized_energy_evolution (fun s => (K s).operator) (fun i s => value period (e i s))
    t δ c β C ν K' e'
    (fun i => transportOperator period hq κ m z (restrictOperator period (by norm_num : 1 ≤ 2) (e i t)))
    (fun i => G.operator (p i)) forcing (fun i => jetLaplacian period (toJet period (e i t)))
    hδ hc hβ hC hν hcoer hKt het hsymL heq hpL htL hheat
  have hop : ‖(K t).operator‖ ≤ (K t).bound :=
    coefficientOperator_norm_le (K t).coefficient (K t).measurable (K t).bound (K t).norm_bound
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hop hc.le) (familyNorm_nonneg forcing)) _)

end EulerSobolevViscousEnergy
end
end EulerChunkUnit

section EulerChunkUnit

/-! Genuine continuous energy paths and their weighted strong limits. -/

noncomputable section

namespace EulerSobolevEnergyPaths

open MeasureTheory Set InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace
  EulerMetricPathConvergence EulerWeightedForcingTime EulerTimeLpPairing EulerTimeLp
  EulerVolterraConvolution EulerPacketWeights EulerWeightedCylinderEnergy EulerFiniteMetricEnergy
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]

/-- Underlying L² values of a finite actual Sobolev family form a bounded linear map. -/
def familyValueOperator (q : ℕ) {I : Type*} :
    (I → SobolevSpace period q) →L[ℝ] (I → LiftL2 period) :=
  ContinuousLinearMap.pi (fun i => (valueOperator period q).comp (ContinuousLinearMap.proj i))

/-- The genuine L² field-family path underlying an actual Sobolev family path. -/
def familyValuePath (q : ℕ) {I : Type*} (T : ℝ)
    (u : C(Icc (0 : ℝ) T, I → SobolevSpace period q)) : C(Icc (0 : ℝ) T, I → LiftL2 period) :=
  (familyValueOperator period q).compLeftContinuous ℝ (Icc (0 : ℝ) T) u

/-- Family-path values are the literal underlying L² values of the Sobolev fields. -/
theorem familyValuePath_apply (q : ℕ) {I : Type*} (T : ℝ)
    (u : C(Icc (0 : ℝ) T, I → SobolevSpace period q)) (t : Icc (0 : ℝ) T) (i : I) :
    familyValuePath period q T u t i = value period (u t i) := rfl

omit [Fact (0 < period)] in
/-- The actual factorial Gevrey weight along a continuous radius path. -/
def gevreyWeightPath (T : ℝ) (ρ : C(Icc (0 : ℝ) T, ℝ)) (n : ℕ) : C(Icc (0 : ℝ) T, ℝ) :=
  ⟨fun t => weight (ρ t) n, (ρ.continuous.pow n).div_const ((n.factorial : ℝ)^2)⟩

omit [Fact (0 < period)] in
/-- The actual radius-loss weight along the same radius path. -/
def gevreyLossWeightPath (T : ℝ) (ρ : C(Icc (0 : ℝ) T, ℝ)) (n : ℕ) : C(Icc (0 : ℝ) T, ℝ) :=
  (n : ℝ) • gevreyWeightPath T ρ n

/-- A continuous-path weighted forcing integral is exactly its genuine Bochner forcing pairing. -/
theorem forcing_integral_eq {A I : Type*} [Fintype A] [Fintype I]
    (T : ℝ) (hT : 0 ≤ T) (c : C(Icc (0 : ℝ) T, ℝ))
    (w : A → C(Icc (0 : ℝ) T, ℝ)) (F : A → C(Icc (0 : ℝ) T, I → LiftL2 period)) :
    (∫ t, pathLp T hT c t * weightedForcingTime T hT w (fun i => pathLp T hT (F i)) t ∂timeMeasure T) =
      ∫ t in (0 : ℝ)..T, extendPath T hT c t * extendPath T hT (weightedForcingPath T w F) t := by
  rw [weightedForcingTime_pathLp, ← inner_eq_integral, path_inner_eq_integral]

/-- Finite actual weighted metric energy passes through uniform field limits and strong L² forcing limits, preserving the signed radius-loss integral. -/
theorem weighted_energy_limit {A I : Type*} [Fintype A] [Fintype I]
    (T : ℝ) (hT : 0 ≤ T) (w loss : A → C(Icc (0 : ℝ) T, ℝ))
    (K : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (a b c : C(Icc (0 : ℝ) T, ℝ))
    (E : ℕ → A → C(Icc (0 : ℝ) T, I → LiftL2 period))
    (F : ℕ → A → C(Icc (0 : ℝ) T, I → LiftL2 period))
    (e : A → C(Icc (0 : ℝ) T, I → LiftL2 period)) (f : A → TimeLp T (I → LiftL2 period))
    (hE : ∀ i, Filter.Tendsto (fun n => E n i) Filter.atTop (𝓝 (e i)))
    (hF : ∀ i, Filter.Tendsto (fun n => pathLp T hT (F n i)) Filter.atTop (𝓝 (f i)))
    (henergy : ∀ n, weightedMetricPath T w K (E n) ⟨T, hT, le_rfl⟩ -
      weightedMetricPath T w K (E n) ⟨0, le_rfl, hT⟩ ≤
      (∫ t in (0 : ℝ)..T, extendPath T hT a t * extendPath T hT (weightedMetricPath T w K (E n)) t) +
      (∫ t in (0 : ℝ)..T, extendPath T hT b t * extendPath T hT (weightedMetricPath T loss K (E n)) t) +
      ∫ t in (0 : ℝ)..T, extendPath T hT c t * extendPath T hT (weightedForcingPath T w (F n)) t) :
    weightedMetricPath T w K e ⟨T, hT, le_rfl⟩ - weightedMetricPath T w K e ⟨0, le_rfl, hT⟩ ≤
      (∫ t in (0 : ℝ)..T, extendPath T hT a t * extendPath T hT (weightedMetricPath T w K e) t) +
      (∫ t in (0 : ℝ)..T, extendPath T hT b t * extendPath T hT (weightedMetricPath T loss K e) t) +
      ∫ t, pathLp T hT c t * weightedForcingTime T hT w f t ∂timeMeasure T := by
  apply integral_energy_limit T hT a b (pathLp T hT c)
    (fun n => weightedMetricPath T w K (E n)) (fun n => weightedMetricPath T loss K (E n))
    (fun n => weightedForcingTime T hT w (fun i => pathLp T hT (F n i)))
    (weightedMetricPath T w K e) (weightedMetricPath T loss K e) (weightedForcingTime T hT w f)
    (weightedMetricPath_tendsto T w K E e hE) (weightedMetricPath_tendsto T loss K E e hE)
    (weightedForcingTime_tendsto T hT w (fun n i => pathLp T hT (F n i)) f hF)
  intro n
  rw [forcing_integral_eq period]
  exact henergy n

end EulerSobolevEnergyPaths
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual finite energy families of all required derivative words and their strong weighted limits. -/

noncomputable section

namespace EulerRegularizedEnergyFamily

open MeasureTheory Set EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerRegularizedWordEquation
  EulerRegularizedForcingWord EulerRegularizedTopBlocks EulerTimeFamily EulerTimeLp EulerVolterraConvolution
  EulerMetricPathConvergence EulerWeightedForcingTime EulerSobolevEnergyPaths
open scoped Topology

variable (period : ℝ) [Fact (0 < period)]
variable {α β : Type*} [Fintype α] [Fintype β] {q : ℕ}

/-- A finite actual family of energy-order heat-regularized Sobolev word paths. -/
def regularizedFamily (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (n : ℕ) (T : ℝ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (i : α) :
    C(Icc (0 : ℝ) T, β → SobolevSpace period 2) :=
  familyPath T (fun j => regularizedWordPath period (hd i j) n (w i j) T u)

/-- The genuine L² values of the regularized energy-word family. -/
def regularizedValueFamily (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (n : ℕ) (T : ℝ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (i : α) :
    C(Icc (0 : ℝ) T, β → LiftL2 period) :=
  familyPath T (fun j => (valueOperator period 2).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    (regularizedWordPath period (hd i j) n (w i j) T u))

/-- The actual original energy-order derivative family as a continuous L² path. -/
def energyValueFamily (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (T : ℝ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (i : α) :
    C(Icc (0 : ℝ) T, β → LiftL2 period) :=
  familyPath T (fun j => (valueOperator period 0).compLeftContinuous ℝ (Icc (0 : ℝ) T)
    (energyWordPath period (hd i j) (w i j) T u))

omit [Fintype α] [Fintype β] in
/-- Every actual finite family of regularized derivative values converges uniformly, including its top order. -/
theorem regularizedValueFamily_tendsto (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (T : ℝ)
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1))) (i : α) :
    Filter.Tendsto (fun n => regularizedValueFamily period d w hd n T u i) Filter.atTop
      (𝓝 (energyValueFamily period d w hd T u i)) :=
  familyPath_tendsto T _ _ (fun j => regularizedWordPath_value_tendsto period (hd i j) (w i j) T u)

/-- The actual finite family of regularized forcing words in the differentiated PDE. -/
def regularizedForcingFamily (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (n : ℕ) (T : ℝ)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (f p : C(Icc (0 : ℝ) T, SobolevSpace period q)) (i : α) :
    C(Icc (0 : ℝ) T, β → LiftL2 period) :=
  familyPath T (fun j => forcingWordPath period (hd i j) n (w i j) T A G u f p)

/-- The limiting actual finite forcing family represented in Bochner L² time. -/
def forcingFamilyTime (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (U : TimeLp T (SobolevSpace period (2+q))) (F P : TimeLp T (SobolevSpace period (q+1))) (i : α) :
    TimeLp T (β → LiftL2 period) :=
  familyTime T (fun j => forcingWordTime period (hd i j) (w i j) T hT A G U F P)

omit [Fintype α] in
/-- Every actual finite forcing family converges strongly by the genuine word-level maximal regularity argument. -/
theorem regularizedForcingFamily_tendsto (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (T : ℝ) (hT : 0 ≤ T)
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (f p : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (U : TimeLp T (SobolevSpace period (2+q))) (F P : TimeLp T (SobolevSpace period (q+1)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) Filter.atTop (𝓝 U))
    (hF : (fun t => truncateOperator period q (F t)) =ᵐ[timeMeasure T] extendPath T hT f)
    (hP : (fun t => truncateOperator period q (P t)) =ᵐ[timeMeasure T] extendPath T hT p) (i : α) :
    Filter.Tendsto (fun n => pathLp T hT (regularizedForcingFamily period d w hd n T A G u f p i)) Filter.atTop
      (𝓝 (forcingFamilyTime period d w hd T hT A G U F P i)) := by
  have h := familyTime_tendsto T _ _ (fun j =>
    forcingWordPath_time_tendsto period (hd i j) (w i j) T hT A G u f p U F P hU hF hP)
  simpa only [familyTime_pathLp, regularizedForcingFamily, forcingFamilyTime] using h

/-- Computed weighted forcing paths converge to the actual weighted norm of the limiting PDE forcing family. -/
theorem regularizedWeightedForcing_tendsto (d : α → β → ℕ) (w : ∀ i j, Fin (d i j) → Fin 4)
    (hd : ∀ i j, d i j ≤ q+1) (T : ℝ) (hT : 0 ≤ T) (weights : α → C(Icc (0 : ℝ) T, ℝ))
    (A : C(Icc (0 : ℝ) T, SobolevSpace period 1 →L[ℝ] LiftL2 period))
    (G : C(Icc (0 : ℝ) T, LiftL2 period →L[ℝ] LiftL2 period))
    (u : C(Icc (0 : ℝ) T, SobolevSpace period (q+1)))
    (f p : C(Icc (0 : ℝ) T, SobolevSpace period q))
    (U : TimeLp T (SobolevSpace period (2+q))) (F P : TimeLp T (SobolevSpace period (q+1)))
    (hU : Filter.Tendsto (fun n => pathLp T hT (maximalApproximation period q T n u)) Filter.atTop (𝓝 U))
    (hF : (fun t => truncateOperator period q (F t)) =ᵐ[timeMeasure T] extendPath T hT f)
    (hP : (fun t => truncateOperator period q (P t)) =ᵐ[timeMeasure T] extendPath T hT p) :
    Filter.Tendsto (fun n => pathLp T hT (weightedForcingPath T weights
      (regularizedForcingFamily period d w hd n T A G u f p))) Filter.atTop
      (𝓝 (weightedForcingTime T hT weights (forcingFamilyTime period d w hd T hT A G U F P))) := by
  have h := weightedForcingTime_tendsto T hT weights _ _
    (regularizedForcingFamily_tendsto period d w hd T hT A G u f p U F P hU hF hP)
  simpa only [weightedForcingTime_pathLp] using h

end EulerRegularizedEnergyFamily
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact concatenated coordinates connecting energy regularization to the actual external/base Gevrey forcing. -/

noncomputable section

namespace EulerEnergyWordCoordinates

open EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerSobolevWordBlocks EulerSobolevWordLevel
  EulerMildTopWord EulerGevreyDifferentiatedEquation EulerGevreyMetricComparison EulerBaseWordMetric
  EulerRegularizedEnergyFamily EulerRegularizedWordEquation EulerH6Pressure

variable (period : ℝ) [Fact (0 < period)]

/-- A derivative of a genuine word-at-level block is the literal concatenated strong derivative. -/
theorem wordAtLevel_word {s : ℕ} (q n : ℕ) (w : Fin n → Fin 4) (h : n+q ≤ s)
    (u : SobolevSpace period s) {m : ℕ} (hm : m ≤ q) (v : Fin m → Fin 4) :
    word period (wordAtLevel period q n w h u) hm v =
      word period u (by omega : m+n ≤ s) (Fin.append v w) := by
  change word period (wordBlock period q n w (restrictOperator period (by omega : q+n ≤ s) u)) hm v = _
  rw [wordBlock_word]
  rfl

/-- Bounded word blocks and the spatial-estimate word-at-level operator are the same genuine map. -/
theorem boundedWordBlock_eq_wordAtLevel {s : ℕ} (q n : ℕ) (h : q+n ≤ s) (w : Fin n → Fin 4) :
    boundedWordBlock period q n h w = wordAtLevel period q n w (by omega : n+q ≤ s) := rfl

/-- Two actual Sobolev word blocks compose by literal word concatenation. -/
theorem wordAtLevel_comp {s p q n m : ℕ} (w : Fin n → Fin 4) (v : Fin m → Fin 4)
    (h : n+q ≤ s) (h' : m+p ≤ q) (u : SobolevSpace period s) :
    wordAtLevel period p m v h' (wordAtLevel period q n w h u) =
      wordAtLevel period p (m+n) (Fin.append v w) (by omega : m+n+p ≤ s) u := by
  apply value_injective period
  rw [wordAtLevel_value, toJet_word period _ (by omega : m ≤ q), wordAtLevel_word,
    wordAtLevel_value, toJet_word period _ (by omega : m+n ≤ s)]

/-- The total derivative length in one external/base energy component. -/
def energyLength {N q : ℕ} (I : ExternalWord N) (a : BaseWord q) : ℕ := a.1.val+I.1.val

/-- The literal base-then-external concatenated derivative word of an energy component. -/
def energyWord {N q : ℕ} (I : ExternalWord N) (a : BaseWord q) : Fin (energyLength I a) → Fin 4 :=
  Fin.append a.2 I.2

/-- Every total energy word stays below the advertised external-plus-base cutoff. -/
theorem energyLength_le {s N q : ℕ} (h : N+q ≤ s) (I : ExternalWord N) (a : BaseWord q) :
    energyLength I a ≤ s := by
  have := I.1.isLt
  have := a.1.isLt
  dsimp [energyLength]
  omega

/-- The actual external/base metric-energy coordinate is exactly its concatenated strong derivative. -/
theorem energyValues_eq_word {s : ℕ} (q N : ℕ) (hN : N+q ≤ s)
    (I : ExternalWord N) (a : BaseWord q) (u : SobolevSpace period s) :
    energyValues period q N hN u I a = word period u (energyLength_le hN I a) (energyWord I a) := by
  rw [← energyWordOperator_apply]
  change value period (wordAtLevel period 0 a.1.val a.2 (by have := a.1.isLt; omega)
    (wordAtLevel period q I.1.val I.2 (by have := I.1.isLt; omega) u)) = _
  rw [wordAtLevel_value, toJet_word period _ (by have := a.1.isLt; omega), wordAtLevel_word]
  rfl

/-- The actual continuous energy family used by regularization is exactly the spatial Gevrey energy family. -/
theorem energyValueFamily_eq {s : ℕ} (q N : ℕ) (hN : N+q ≤ s+1) (T : ℝ)
    (u : C(Set.Icc (0 : ℝ) T, SobolevSpace period (s+1)))
    (I : ExternalWord N) (t : Set.Icc (0 : ℝ) T) :
    energyValueFamily period energyLength energyWord (energyLength_le hN) T u I t =
      energyValues period q N hN (u t) I := by
  funext a
  change value period (boundedWordBlock period 0 (energyLength I a) (by have := energyLength_le hN I a; omega)
    (energyWord I a) (u t)) = _
  rw [boundedWordBlock_value, energyValues_eq_word]

/-- The H¹ concatenated word is exactly the twice-blocked derivative used by the actual top transport. -/
theorem topTransport_block {s N : ℕ} (hN : N+6 ≤ s) (I : ExternalWord N) (a : BaseWord 6)
    (u : SobolevSpace period (s+1)) :
    boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega) (energyWord I a) u =
      wordAtLevel period 1 a.1.val a.2 (by have := a.1.isLt; omega)
        (wordAtLevel period 7 I.1.val I.2 (by have := I.1.isLt; omega) u) := by
  rw [wordAtLevel_comp, boundedWordBlock_eq_wordAtLevel]
  rfl

end EulerEnergyWordCoordinates
end
end EulerChunkUnit

section EulerChunkUnit

/-! Exact identification of the limiting actual metric forcing with the seven spatial correction terms. -/

noncomputable section

namespace EulerEnergyForcingIdentity

open InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerSobolevCoefficientPressure EulerSobolevTransport EulerSobolevL2Product
  EulerSobolevMetricTransport EulerGevreyDifferentiatedEquation EulerGevreyCorrectionForcing
  EulerEnergyWordCoordinates EulerGevreyMetricComparison EulerBaseWordMetric EulerMildTopWord
  EulerSobolevWordLevel

variable (period : ℝ) [Fact (0 < period)]

/-- The actual H¹→L² transport depends only on the underlying velocity field, independently of its Sobolev order. -/
theorem transportOperator_of_value_eq {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) (κ : ℝ) (m : Vector3)
    (u : SobolevSpace period p) (v : SobolevSpace period q) (huv : value period u = value period v)
    (e : SobolevSpace period 1) : transportOperator period hp κ m u e = transportOperator period hq κ m v e := by
  rw [transportOperator_apply, transportOperator_apply]
  exact Finset.sum_congr rfl (fun i _ => scalarProduct_of_value_eq period hp hq
    (velocityComponents κ m i) u v huv (value period (derivativeOperator period 0 i e)))

/-- The literal metric transport of a concatenated energy word is exactly the top transport in the spatial telescope. -/
theorem metric_topTransport {s N : ℕ} (hs : 6 ≤ s) (hN : N+6 ≤ s) (κ : ℝ) (m : Vector3)
    (z : SobolevSpace period s) (u v : SobolevSpace period (s+1))
    (hzu : value period z = value period u) (I : ExternalWord N) (a : BaseWord 6) :
    transportOperator period (by omega : 3 ≤ s) κ m z
      (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega) (energyWord I a) v) =
      topTransport period N hN (velocityComponents κ m) u v I a := by
  rw [topTransport_block period hN I a v]
  change _ = EulerTransportL2Bilinear.transportL2Bilinear period (by norm_num : 3 ≤ 7) (velocityComponents κ m)
    (restrictOperator period (by omega : 7 ≤ s+1) u) _
  rw [EulerTransportL2Bilinear.transportL2Bilinear_eq_metric]
  apply transportOperator_of_value_eq period (by omega : 3 ≤ s) (by norm_num : 3 ≤ 7) κ m z _ _ _
  exact hzu

/-- Negating a genuine Sobolev field negates every exact external/base energy word. -/
theorem energyValues_neg {s : ℕ} (q N : ℕ) (hN : N+q ≤ s) (u : SobolevSpace period s)
    (I : ExternalWord N) (a : BaseWord q) :
    energyValues period q N hN (-u) I a = -energyValues period q N hN u I a := by
  rw [← energyWordOperator_apply, ← energyWordOperator_apply, map_neg]

/-- The actual source-plus-transport-plus-signed-pressure forcing equals precisely the seven correction terms. -/
theorem forcing_word_telescope {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A) (K0 : CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (κ : ℝ) (m : Vector3)
    (hL : ∀ i, ‖velocityComponents κ m i‖ ≤ 1)
    (z : SobolevSpace period s) (u v : SobolevSpace period (s+1)) (hzu : value period z = value period u)
    (f p0 p1 : SobolevSpace period s) (I : ExternalWord N) (a : BaseWord 6) :
    word period (-(transportBilinear period hs (velocityComponents κ m) hL u v + f -
      coefficientSobolevOperator period K p0 - coefficientSobolevOperator period K p1))
      (energyLength_le hN I a) (energyWord I a) +
      transportOperator period (by omega : 3 ≤ s) κ m z
        (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega) (energyWord I a) v) +
      A.operator (word period (-(p0+p1)) (energyLength_le hN I a) (energyWord I a)) =
      correctionForcing period hs K K0 N hN (velocityComponents κ m) hL u v f p0 p1 I a := by
  let raw := transportBilinear period hs (velocityComponents κ m) hL u v + f -
    coefficientSobolevOperator period K p0 - coefficientSobolevOperator period K p1
  have hn (v' : SobolevSpace period s) :
      word period (-v') (energyLength_le hN I a) (energyWord I a) = -energyValues period 6 N hN v' I a :=
    (energyValues_eq_word period 6 N hN I a (-v')).symm.trans
      (energyValues_neg period 6 N hN v' I a)
  have hp : A.operator (word period (-(p0+p1)) (energyLength_le hN I a) (energyWord I a)) =
      -(A.operator (energyValues period 6 N hN (p0+p1) I a)) :=
    (congrArg A.operator (hn (p0+p1))).trans (map_neg A.operator _)
  have ht := metric_topTransport period hs hN κ m z u v hzu I a
  have he := congrFun (congrFun (correction_differentiated_identity period hs K K0 N hN
    (velocityComponents κ m) hL u v f p0 p1) I) a
  simp only [Pi.sub_apply] at he
  change word period (-raw) (energyLength_le hN I a) (energyWord I a) + _ + _ = _
  rw [hn raw, hp, ht]
  change energyValues period 6 N hN raw I a = _ at he
  rw [he]
  abel

end EulerEnergyForcingIdentity
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual coercive projected sources have precisely the signed energy forcing required by the differentiated equation. -/

noncomputable section

namespace EulerProjectedEnergyForcing

open InnerProductSpace EulerLiftedGradientSpace EulerCylinderSobolevSpace EulerCylinderSobolev EulerSpatialSobolevInverse
  EulerSobolevCoefficientPressure EulerSobolevTransport EulerEnergyWordCoordinates EulerEnergyForcingIdentity
  EulerGevreyCorrectionForcing EulerGevreyDifferentiatedEquation EulerGevreyMetricComparison EulerBaseWordMetric
  EulerMildTopWord

variable (period : ℝ) [Fact (0 < period)]

/-- The actual pressure-projected negative source splits into its two positive pressure solves with the literal PDE signs. -/
theorem projected_negative_split {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ) (T F : SobolevSpace period s) :
    -(projectedSourceOperator period K κ m c hc hpos (T+F)) =
      -(T+F-coefficientSobolevOperator period K (pressureSobolevOperator period K κ m c hc hpos F)-
        coefficientSobolevOperator period K (pressureSobolevOperator period K κ m c hc hpos T)) := by
  let P := pressureSobolevOperator period K κ m c hc hpos
  let G := coefficientSobolevOperator period K
  change -(T+F-G (P (T+F))) = -(T+F-G (P F)-G (P T))
  rw [map_add P T F, map_add G (P T) (P F)]
  abel

/-- The signed actual pressure is the negative sum of the two genuine component pressure solves. -/
theorem pressure_negative_split {s : ℕ} {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ) (T F : SobolevSpace period s) :
    -(pressureSobolevOperator period K κ m c hc hpos (T+F)) =
      -(pressureSobolevOperator period K κ m c hc hpos F + pressureSobolevOperator period K κ m c hc hpos T) := by
  rw [map_add]
  exact congrArg (fun x : SobolevSpace period s => -x) (add_comm _ _)

/-- The actual coercive projected source and actual signed pressure give exactly the seven differentiated correction terms. -/
theorem projected_forcing_word {s : ℕ} (hs : 6 ≤ s) {A : SmoothCoefficient period}
    (K : CoefficientJet period standardDirection s A) (K0 : CoefficientJet period standardDirection 6 A)
    (N : ℕ) (hN : N+6 ≤ s) (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c*‖v‖^2 ≤ ⟪A.coefficient x v,v⟫_ℝ)
    (hL : ∀ i, ‖velocityComponents κ m i‖ ≤ 1)
    (z : SobolevSpace period s) (u v : SobolevSpace period (s+1)) (hzu : value period z = value period u)
    (f : SobolevSpace period s) (I : ExternalWord N) (a : BaseWord 6) :
    word period (-(projectedSourceOperator period K κ m c hc hpos
      (transportBilinear period hs (velocityComponents κ m) hL u v+f)))
      (energyLength_le hN I a) (energyWord I a) +
      EulerSobolevMetricTransport.transportOperator period (by omega : 3 ≤ s) κ m z
        (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega) (energyWord I a) v) +
      A.operator (word period (-(pressureSobolevOperator period K κ m c hc hpos
        (transportBilinear period hs (velocityComponents κ m) hL u v+f)))
        (energyLength_le hN I a) (energyWord I a)) =
      correctionForcing period hs K K0 N hN (velocityComponents κ m) hL u v f
        (pressureSobolevOperator period K κ m c hc hpos f)
        (pressureSobolevOperator period K κ m c hc hpos
          (transportBilinear period hs (velocityComponents κ m) hL u v)) I a := by
  let TV := transportBilinear period hs (velocityComponents κ m) hL u v
  let D := wordOperator period (⟨⟨energyLength I a, Nat.lt_succ_of_le (energyLength_le hN I a)⟩,energyWord I a⟩ : SobolevWord s)
  let Tr := EulerSobolevMetricTransport.transportOperator period (by omega : 3 ≤ s) κ m z
    (boundedWordBlock period 1 (energyLength I a) (by have := energyLength_le hN I a; omega) (energyWord I a) v)
  have hf := projected_negative_split period K κ m c hc hpos TV f
  have hp := pressure_negative_split period K κ m c hc hpos TV f
  have he := forcing_word_telescope period hs K K0 N hN κ m hL z u v hzu f
    (pressureSobolevOperator period K κ m c hc hpos f)
    (pressureSobolevOperator period K κ m c hc hpos TV) I a
  have hh := congrArg₂ (fun x y : LiftL2 period => x+Tr+A.operator y) (congrArg D hf) (congrArg D hp)
  exact hh.trans he

end EulerProjectedEnergyForcing
end
end EulerChunkUnit


