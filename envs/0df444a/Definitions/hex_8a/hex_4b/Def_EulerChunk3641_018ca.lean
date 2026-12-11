-- Prove2me | Definitions.hex_8a.hex_4b.Def_EulerChunk3641_018ca
-- name    : EulerChunk3641_018ca
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:33:43.793049+00:00
-- url     : https://prove2.me/theorems/8a4b3498-2fd4-52f7-ad56-9f98071c02c2
-- title:
--   EulerChunk3641_018ca
-- statement:
--   EulerChunk3641_018ca is the next chunk of the Euler equation development (POST-SEQUENCE row109, order idx125, pred 018bb row108), importing only the published server module Def_EulerChunk3641_018bb. It carries EulerChunkUnit sections preserved verbatim from the canonical chunk_018ca modulo imports (124 canonical imports stripped, body byte-identical from first section EulerChunkUnit, sole-L1 successor). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_018bb (PUBLISHED run488 2nd poll, job 3f309896, tid 98311e3a, server sha 81b13b09); FULL expanded guard ZERO including comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix-reg/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate488 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_018ca (4.7s) WALL 6.41s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted), FULL64 recomputed fresh == keeper metadata/handoffs/euler/018ca-successor/metadata.json.

import Definitions.hex_98.hex_31.Def_EulerChunk3641_018bb

section EulerChunkUnit

/-! The physical tensor estimate controls differences of actual L²
representatives, which supplies time continuity without a domination premise. -/

noncomputable section

namespace EulerCylinderPhysicalTensor

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderSobolev
  EulerGraphPressurePotential EulerMetricTransport
open scoped ContDiff

variable (P k : ℝ) (m : Vector3)

theorem physicalTensor_norm_le_of_ae (f : LiftDomain P → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x)) (n : ℕ)
    (u : (Fin n → Fin 4) → Lp Vector3 2 (volume : Measure Vector3))
    (hu : ∀ w, (u w : Vector3 → Vector3) =ᵐ[volume]
      fun x => iteratedFieldDerivative P w f (cylinderGraph P k m x))
    (v : Lp (Vector3 [×n]→L[ℝ] Vector3) 2 (volume : Measure Vector3))
    (hv : (v : Vector3 → (Vector3 [×n]→L[ℝ] Vector3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (physicalField P k m f)) :
    ‖v‖ ≤ frequencyFactor k m^n * ∑ w, ‖u w‖ := by
  have he : v = physicalTensorLp P k m f hf n u hu :=
    Lp.ext (hv.trans (physicalTensorLp_ae P k m f hf n u hu).symm)
  rw [he]
  exact physicalTensorLp_norm_le P k m f hf n u hu

theorem physicalTensor_difference_norm_le (f g : LiftDomain P → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift P f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift P g x)) (n : ℕ)
    (u v : (Fin n → Fin 4) → Lp Vector3 2 (volume : Measure Vector3))
    (hu : ∀ w, (u w : Vector3 → Vector3) =ᵐ[volume]
      fun x => iteratedFieldDerivative P w f (cylinderGraph P k m x))
    (hv : ∀ w, (v w : Vector3 → Vector3) =ᵐ[volume]
      fun x => iteratedFieldDerivative P w g (cylinderGraph P k m x))
    (F G : Lp (Vector3 [×n]→L[ℝ] Vector3) 2 (volume : Measure Vector3))
    (hF : (F : Vector3 → (Vector3 [×n]→L[ℝ] Vector3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (physicalField P k m f))
    (hG : (G : Vector3 → (Vector3 [×n]→L[ℝ] Vector3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (physicalField P k m g)) :
    ‖F-G‖ ≤ frequencyFactor k m^n * ∑ w, ‖u w-v w‖ := by
  refine physicalTensor_norm_le_of_ae P k m (fun x => f x-g x)
    (fun x => (hf x).sub (hg x)) n (fun w => u w-v w) ?_ (F-G) ?_
  · intro w
    filter_upwards [Lp.coeFn_sub (u w) (v w),hu w,hv w] with x hs hx hy
    exact hs.trans ((congrArg₂ (·-·) hx hy).trans
      (congrFun (EulerMollifierUniform.word_sub P w f g hf hg) (cylinderGraph P k m x)).symm)
  · filter_upwards [Lp.coeFn_sub F G,hF,hG] with x hs hx hy
    have hd := iteratedFDeriv_sub_apply (x := x)
      ((physicalField_contDiff P k m f hf).of_le (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
      ((physicalField_contDiff P k m g hg).of_le (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))).contDiffAt
    exact hs.trans ((congrArg₂ (·-·) hx hy).trans hd.symm)

end EulerCylinderPhysicalTensor
end
end EulerChunkUnit

section EulerChunkUnit

/-! Every ordinary spatial derivative tensor of the actual physical graph
field is a continuous L² path. The proof controls differences by the genuine
continuous cylinder-word graph paths. -/

noncomputable section

namespace EulerAllOrderCorrectionData.FieldTower

open Set MeasureTheory Filter EulerLiftedGradientSpace EulerCylinderSobolev
  EulerMetricTransport EulerCylinderPhysicalTensor
open scoped Topology

variable {P T : ℝ} [Fact (0 < P)] (A : EulerAllOrderCorrectionData.FieldTower P T)
  (k : ℝ) (m : Vector3)

theorem physicalTensorValue_sub_norm_le (n : ℕ) (t s : Icc (0 : ℝ) T) :
    ‖A.physicalTensorValue k m n t-A.physicalTensorValue k m n s‖ ≤
      frequencyFactor k m^n * ∑ w : Fin n → Fin 4,
        ‖A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t-
          A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w s‖ :=
  physicalTensor_difference_norm_le P k m (A.pointField t) (A.pointField s)
    (A.pointField_smooth t) (A.pointField_smooth s) n
    (fun w => A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)
    (fun w => A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w s)
    (fun w => A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n w t)
    (fun w => A.canonicalGraphWordPath_ae (physicalPhase P k m) (physicalPhase_continuous P k m) n w s)
    (A.physicalTensorValue k m n t) (A.physicalTensorValue k m n s)
    (A.physicalTensorValue_ae k m n t) (A.physicalTensorValue_ae k m n s)

theorem physicalTensorValue_continuous (n : ℕ) :
    Continuous (A.physicalTensorValue k m n) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  rw [ContinuousAt,tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun s => norm_nonneg _)
    (fun s => A.physicalTensorValue_sub_norm_le k m n s t) ?_
  have hc : Continuous (fun s : Icc (0 : ℝ) T => frequencyFactor k m^n * ∑ w : Fin n → Fin 4,
      ‖A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w s-
        A.canonicalGraphWordPath (physicalPhase P k m) (physicalPhase_continuous P k m) n w t‖) :=
    continuous_const.mul (continuous_finsetSum _ (fun w _ =>
      ((A.canonicalGraphWordPath (physicalPhase P k m)
        (physicalPhase_continuous P k m) n w).continuous.sub continuous_const).norm))
  simpa only [sub_self,norm_zero,Finset.sum_const_zero,mul_zero] using hc.tendsto t

/-- The physical tensor path is constructed from the actual graph field;
continuity is a theorem rather than an additional packet hypothesis. -/
def physicalTensorPath (n : ℕ) :
    C(Icc (0 : ℝ) T,Lp (Vector3 [×n]→L[ℝ] Vector3) 2 (volume : Measure Vector3)) :=
  ⟨A.physicalTensorValue k m n,A.physicalTensorValue_continuous k m n⟩

theorem physicalTensorPath_ae (n : ℕ) (t : Icc (0 : ℝ) T) :
    (A.physicalTensorPath k m n t : Vector3 → (Vector3 [×n]→L[ℝ] Vector3)) =ᵐ[volume]
      iteratedFDeriv ℝ n (A.physicalPointField k m t) :=
  A.physicalTensorValue_ae k m n t

end EulerAllOrderCorrectionData.FieldTower
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine determinant-one flow transports continuous spatial L² paths
through its actual inverse, preserving the norm exactly. -/

noncomputable section

namespace EulerFlowL2Transport

open Set MeasureTheory EulerLiftedGradientSpace EulerMetricTransport

def inverseHomeomorph (X Y : Vector3 → Vector3)
    (hYX : Function.LeftInverse Y X) (hXY : Function.RightInverse Y X)
    (hX : Continuous X) (hY : Continuous Y) : Vector3 ≃ₜ Vector3 where
  toFun := X
  invFun := Y
  left_inv := hYX
  right_inv := hXY
  continuous_toFun := hX
  continuous_invFun := hY

theorem inverse_measurePreserving (X Y : Vector3 → Vector3)
    (F : Vector3 → Vector3 →L[ℝ] Vector3)
    (hX : ∀ x, HasFDerivAt X (F x) x)
    (hYX : Function.LeftInverse Y X) (hXY : Function.RightInverse Y X)
    (hY : Continuous Y) (hdet : ∀ x, (F x).det=1) :
    MeasurePreserving Y volume volume := by
  let e := inverseHomeomorph X Y hYX hXY
    (continuous_iff_continuousAt.mpr (fun x => (hX x).continuousAt)) hY
  have hm : MeasurePreserving e.toMeasurableEquiv volume volume :=
    EulerDeformationVolume.measurePreserving_of_det_one volume X F hX
      ⟨hYX.injective,hXY.surjective⟩ hdet
  exact MeasurePreserving.symm e.toMeasurableEquiv hm

variable {K E : Type*} [TopologicalSpace K] [NormedAddCommGroup E]
  (X Y : K → Vector3 → Vector3) (F : K → Vector3 → Vector3 →L[ℝ] Vector3)
  (hX : ∀ t x, HasFDerivAt (X t) (F t x) x)
  (hYX : ∀ t, Function.LeftInverse (Y t) (X t))
  (hXY : ∀ t, Function.RightInverse (Y t) (X t))
  (hY : Continuous (Function.uncurry Y)) (hdet : ∀ t x, (F t x).det=1)

def inversePath : C(K,C(Vector3,Vector3)) :=
  (⟨Function.uncurry Y,hY⟩ : C(K × Vector3,Vector3)).curry

include hX hYX hXY hY hdet in
theorem inversePath_measurePreserving (t : K) :
    MeasurePreserving (inversePath Y hY t) volume volume :=
  inverse_measurePreserving (X t) (Y t) (F t) (hX t) (hYX t) (hXY t)
    (Continuous.uncurry_left t hY) (hdet t)

/-- No operator-norm continuity of composition is assumed. Joint strong
continuity follows from actual continuity and preservation of volume. -/
def transportPath (u : C(K,Lp E 2 (volume : Measure Vector3))) :
    C(K,Lp E 2 (volume : Measure Vector3)) where
  toFun t := Lp.compMeasurePreserving (inversePath Y hY t)
    (inversePath_measurePreserving X Y F hX hYX hXY hY hdet t) (u t)
  continuous_toFun := u.continuous.compMeasurePreservingLp
    (inversePath Y hY).continuous
    (inversePath_measurePreserving X Y F hX hYX hXY hY hdet) (by norm_num)

theorem transportPath_norm (u : C(K,Lp E 2 (volume : Measure Vector3))) (t : K) :
    ‖transportPath X Y F hX hYX hXY hY hdet u t‖ = ‖u t‖ :=
  Lp.norm_compMeasurePreserving (u t)
    (inversePath_measurePreserving X Y F hX hYX hXY hY hdet t)

theorem transportPath_ae (u : C(K,Lp E 2 (volume : Measure Vector3)))
    (f : K → Vector3 → E) (hu : ∀ t, (u t : Vector3 → E) =ᵐ[volume] f t) (t : K) :
    (transportPath X Y F hX hYX hXY hY hdet u t : Vector3 → E) =ᵐ[volume]
      fun x => f t (Y t x) :=
  (Lp.coeFn_compMeasurePreserving (u t)
    (inversePath_measurePreserving X Y F hX hYX hXY hY hdet t)).trans
    ((inversePath_measurePreserving X Y F hX hYX hXY hY hdet t).quasiMeasurePreserving.ae_eq_comp (hu t))

end EulerFlowL2Transport
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual Sobolev integrability under a smooth volume-preserving change
of variables, with an explicit finite-order composition constant. -/

noncomputable section

namespace EulerVolumeSobolevComposition

open Set MeasureTheory EulerMetricTransport EulerLiftedGradientSpace
open scoped ContDiff NNReal ENNReal

variable (f g : Vector3 → Vector3) (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
  (n : ℕ) (D : ℝ) (hD : 0 ≤ D)
  (hjet : ∀ i, 1 ≤ i → i ≤ n → ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ D^i)

include hf hg hjet in
theorem compositionTensor_pointwise (x : Vector3) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      ((n.factorial : ℝ)*D^n) * ∑ i : Fin (n+1), ‖iteratedFDeriv ℝ i.val g (f x)‖ := by
  have h := norm_iteratedFDeriv_comp_le hg hf (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω)) x
    (C := ∑ i : Fin (n+1), ‖iteratedFDeriv ℝ i.val g (f x)‖) (D := D)
    (fun i hi => Finset.single_le_sum
      (f := fun j : Fin (n+1) => ‖iteratedFDeriv ℝ j.val g (f x)‖)
      (fun _ _ => norm_nonneg _)
      (Finset.mem_univ (⟨i,by omega⟩ : Fin (n+1))))
    (fun i h1 hi => hjet i h1 hi x)
  exact h.trans_eq (by ring)

variable (hmp : MeasurePreserving f volume volume)
  (hLp : ∀ i, i ≤ n → MemLp (iteratedFDeriv ℝ i g) 2 volume)

include hmp hLp in
theorem composedJetNorm_memLp (i : Fin (n+1)) :
    MemLp (fun x => ‖iteratedFDeriv ℝ i.val g (f x)‖) 2 volume :=
  ((hLp i (by omega)).norm).comp_measurePreserving hmp

include hf hg hD hjet hmp hLp in
theorem compositionTensor_memLp :
    MemLp (iteratedFDeriv ℝ n (g ∘ f)) 2 volume := by
  have hs : MemLp (fun x => ∑ i : Fin (n+1), ‖iteratedFDeriv ℝ i.val g (f x)‖) 2 volume :=
    memLp_finsetSum _ (fun i _ => composedJetNorm_memLp f g n hmp hLp i)
  have hc : Continuous (iteratedFDeriv ℝ n (g ∘ f)) :=
    (hg.comp hf).continuous_iteratedFDeriv ENat.LEInfty.out
  apply (hs.const_mul ((n.factorial : ℝ)*D^n)).of_le hc.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun _ _ => norm_nonneg _)))]
  exact compositionTensor_pointwise f g hf hg n D hjet x

def compositionTensorLp :
    Lp (Vector3 [×n]→L[ℝ] Vector3) 2 (volume : Measure Vector3) :=
  (compositionTensor_memLp f g hf hg n D hD hjet hmp hLp).toLp (iteratedFDeriv ℝ n (g ∘ f))

theorem compositionTensorLp_norm_le :
    ‖compositionTensorLp f g hf hg n D hD hjet hmp hLp‖ ≤
      ((n.factorial : ℝ)*D^n) * ∑ i : Fin (n+1),
        (eLpNorm (iteratedFDeriv ℝ i.val g) 2 volume).toReal := by
  let β : ℝ≥0 := ⟨(n.factorial : ℝ)*D^n,by positivity⟩
  have hA : eLpNorm (iteratedFDeriv ℝ n (g ∘ f)) 2 volume ≤
      (β : ℝ≥0∞)*eLpNorm (fun x => ∑ i : Fin (n+1), ‖iteratedFDeriv ℝ i.val g (f x)‖) 2 volume := by
    apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    filter_upwards [] with x
    apply NNReal.coe_le_coe.mp
    change ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ ((n.factorial : ℝ)*D^n)*
      ‖∑ i : Fin (n+1), ‖iteratedFDeriv ℝ i.val g (f x)‖‖
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    exact compositionTensor_pointwise f g hf hg n D hjet x
  have he : (fun x => ∑ i : Fin (n+1), ‖iteratedFDeriv ℝ i.val g (f x)‖) =
      ∑ i : Fin (n+1), (fun x => ‖iteratedFDeriv ℝ i.val g (f x)‖) := by
    funext x
    simp only [Finset.sum_apply]
  rw [he] at hA
  have hB := eLpNorm_sum_le (fun i (_ : i ∈ (Finset.univ : Finset (Fin (n+1)))) =>
    (composedJetNorm_memLp f g n hmp hLp i).aestronglyMeasurable)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hc (i : Fin (n+1)) : eLpNorm (fun x => ‖iteratedFDeriv ℝ i.val g (f x)‖) 2 volume =
      eLpNorm (iteratedFDeriv ℝ i.val g) 2 volume := by
    change eLpNorm ((fun y => ‖iteratedFDeriv ℝ i.val g y‖) ∘ f) 2 volume = _
    rw [eLpNorm_comp_measurePreserving (hLp i (by omega)).aestronglyMeasurable.norm hmp,eLpNorm_norm]
  simp_rw [hc] at hB
  have hAB : eLpNorm (iteratedFDeriv ℝ n (g ∘ f)) 2 volume ≤
      (β : ℝ≥0∞)*∑ i : Fin (n+1), eLpNorm (iteratedFDeriv ℝ i.val g) 2 volume := by
    exact hA.trans (mul_le_mul le_rfl hB (by positivity) (by positivity))
  have hfin : (β : ℝ≥0∞)*∑ i : Fin (n+1),
      eLpNorm (iteratedFDeriv ℝ i.val g) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.sum_ne_top.2 (fun i _ => (hLp i (by omega)).eLpNorm_ne_top))
  have hR := ENNReal.toReal_mono hfin hAB
  rw [ENNReal.toReal_mul,ENNReal.coe_toReal,
    ENNReal.toReal_sum (fun (i : Fin (n+1)) _ => (hLp i.val (by omega)).eLpNorm_ne_top)] at hR
  have hβ : (β : ℝ) = (n.factorial : ℝ)*D^n := rfl
  rw [hβ] at hR
  simpa only [compositionTensorLp,Lp.norm_toLp] using hR

end EulerVolumeSobolevComposition
end
end EulerChunkUnit

section EulerChunkUnit

/-! Gevrey-two composition with the outer derivatives in actual L².
Only the inner positive derivatives are bounded in sup norm.  The outer
L² norm is transported by a measure-preserving map, so it is not replaced
by a pointwise bound or by a volume of the ambient domain. -/

noncomputable section

open MeasureTheory
open scoped BigOperators ContDiff ENNReal

namespace EulerGevreyCompositionLp

open EulerGevreyComposition

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def innerPartitionBound {n : ℕ} (B R : ℝ) (c : OrderedFinpartition n) : ℝ :=
  ∏ i, B*R^(c.partSize i)*((c.partSize i).factorial : ℝ)^2

lemma innerPartitionBound_nonneg {n : ℕ} (B R : ℝ) (hB : 0 ≤ B) (hR : 0 ≤ R)
    (c : OrderedFinpartition n) : 0 ≤ innerPartitionBound B R c := by
  unfold innerPartitionBound
  exact Finset.prod_nonneg fun i _ => mul_nonneg (mul_nonneg hB (pow_nonneg hR _)) (sq_nonneg _)

theorem composition_partition_bound (f : E → E) (g : E → F)
    (n : ℕ) (x : E) (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g (f x))
    (B R : ℝ) (_hB : 0 ≤ B) (_hR : 0 ≤ R)
    (hfjet : ∀ j, 0 < j → j ≤ n →
      ‖iteratedFDeriv ℝ j f x‖ ≤ B*R^j*(j.factorial : ℝ)^2) :
    ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤
      ∑ c : OrderedFinpartition n,
        innerPartitionBound B R c*‖iteratedFDeriv ℝ c.length g (f x)‖ := by
  rw [iteratedFDeriv_comp hg hf le_rfl]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  calc
    _ ≤ ‖iteratedFDeriv ℝ c.length g (f x)‖ *
        ∏ i, ‖iteratedFDeriv ℝ (c.partSize i) f x‖ :=
      c.norm_compAlongOrderedFinpartition_le _ _
    _ ≤ ‖iteratedFDeriv ℝ c.length g (f x)‖*innerPartitionBound B R c := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _)
        (fun i _ => hfjet _ (c.partSize_pos i) (c.partSize_le i))
    _ = _ := mul_comm _ _

variable [MeasurableSpace E]

/-- A genuine L² composition estimate with factorial-square growth.
The measurability premise is automatic for smooth finite-dimensional
fields, and no L² premise is required for the composed derivative. -/
theorem composition_memLp_and_bound
    (μ : Measure E) (f : E → E) (g : E → F)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hmp : MeasurePreserving f μ μ) (n : ℕ)
    (hfg : AEStronglyMeasurable (iteratedFDeriv ℝ n (g ∘ f)) μ)
    (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hgLp : ∀ j ≤ n, MemLp (iteratedFDeriv ℝ j g) 2 μ)
    (hgjet : ∀ j ≤ n,
      (eLpNorm (iteratedFDeriv ℝ j g) 2 μ).toReal ≤ A*S^j*(j.factorial : ℝ)^2)
    (hfjet : ∀ j, 0 < j → j ≤ n → ∀ x,
      ‖iteratedFDeriv ℝ j f x‖ ≤ B*R^j*(j.factorial : ℝ)^2) :
    MemLp (iteratedFDeriv ℝ n (g ∘ f)) 2 μ ∧
      (eLpNorm (iteratedFDeriv ℝ n (g ∘ f)) 2 μ).toReal ≤
        A*(R*(B*S+2))^n*(n.factorial : ℝ)^2 := by
  let H : OrderedFinpartition n → E → ℝ := fun c x =>
    innerPartitionBound B R c*‖iteratedFDeriv ℝ c.length g (f x)‖
  have hHpos (c : OrderedFinpartition n) (x : E) : 0 ≤ H c x :=
    mul_nonneg (innerPartitionBound_nonneg B R hB hR c) (norm_nonneg _)
  have hHLp (c : OrderedFinpartition n) : MemLp (H c) 2 μ :=
    (((hgLp c.length c.length_le).norm).comp_measurePreserving hmp).const_mul _
  have hsumLp : MemLp (fun x => ∑ c : OrderedFinpartition n, H c x) 2 μ :=
    memLp_finsetSum _ (fun c _ => hHLp c)
  have hdom (x : E) : ‖iteratedFDeriv ℝ n (g ∘ f) x‖ ≤ ∑ c : OrderedFinpartition n, H c x :=
    composition_partition_bound f g n x
      (hf.contDiffAt.of_le ENat.LEInfty.out) (hg.contDiffAt.of_le ENat.LEInfty.out)
      B R hB hR (fun j hj hjn => hfjet j hj hjn x)
  have hcompLp : MemLp (iteratedFDeriv ℝ n (g ∘ f)) 2 μ := by
    apply hsumLp.of_le hfg
    filter_upwards [] with x
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun c _ => hHpos c x))]
    exact hdom x
  refine ⟨hcompLp,?_⟩
  have he : (fun x => ∑ c : OrderedFinpartition n, H c x) = ∑ c : OrderedFinpartition n, H c := by
    funext x
    simp only [Finset.sum_apply]
  have hsumNorm := eLpNorm_sum_le
    (fun c (_ : c ∈ (Finset.univ : Finset (OrderedFinpartition n))) => (hHLp c).aestronglyMeasurable)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hLpNorm : eLpNorm (iteratedFDeriv ℝ n (g ∘ f)) 2 μ ≤
      ∑ c : OrderedFinpartition n, eLpNorm (H c) 2 μ := by
    apply (eLpNorm_mono_ae_real (Filter.Eventually.of_forall hdom)).trans
    rw [he]
    exact hsumNorm
  have hreal := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr (fun c _ => (hHLp c).eLpNorm_ne_top)) hLpNorm
  rw [ENNReal.toReal_sum (fun c _ => (hHLp c).eLpNorm_ne_top)] at hreal
  have hHnorm (c : OrderedFinpartition n) :
      (eLpNorm (H c) 2 μ).toReal = innerPartitionBound B R c*
        (eLpNorm (iteratedFDeriv ℝ c.length g) 2 μ).toReal := by
    have hfun : H c = innerPartitionBound B R c •
        ((fun y => ‖iteratedFDeriv ℝ c.length g y‖) ∘ f) := rfl
    rw [hfun, eLpNorm_const_smul,
      eLpNorm_comp_measurePreserving (hgLp c.length c.length_le).aestronglyMeasurable.norm hmp,
      eLpNorm_norm, ENNReal.toReal_mul, toReal_enorm,
      Real.norm_of_nonneg (innerPartitionBound_nonneg B R hB hR c)]
  simp_rw [hHnorm] at hreal
  calc
    _ ≤ ∑ c : OrderedFinpartition n, innerPartitionBound B R c*
        (eLpNorm (iteratedFDeriv ℝ c.length g) 2 μ).toReal := hreal
    _ ≤ ∑ c : OrderedFinpartition n, innerPartitionBound B R c*
        (A*S^c.length*(c.length.factorial : ℝ)^2) := by
      exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (hgjet c.length c.length_le) (innerPartitionBound_nonneg B R hB hR c)
    _ = A*R^n*partitionSum n (B*S) := by
      rw [partitionSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      rw [mul_comm]
      exact partition_bound_factorization c A B R S
    _ ≤ A*R^n*((B*S+2)^n*(n.factorial : ℝ)^2) :=
      mul_le_mul_of_nonneg_left (partitionSum_le n (B*S) (mul_nonneg hB hS))
        (mul_nonneg hA (pow_nonneg hR n))
    _ = _ := by rw [mul_pow]; ring

end EulerGevreyCompositionLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! A genuine L² Gevrey product estimate, with the coefficient tensors
bounded uniformly and the field tensors measured in L². It applies on
any base, including cylinder tensors evaluated through a cover section. -/

noncomputable section

namespace EulerGevreyProductLp

open MeasureTheory Filter EulerGevrey
open scoped ContDiff ENNReal

variable {X E V W : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

omit [NormedSpace ℝ V] in
theorem finite_domination {ι : Type*} (μ : Measure X) (I : Finset ι)
    (f : X → V) (hf : AEStronglyMeasurable f μ) (H : ι → X → ℝ)
    (hH : ∀ i ∈ I, MemLp (H i) 2 μ)
    (hdom : ∀ x, ‖f x‖ ≤ ∑ i ∈ I, H i x) :
    MemLp f 2 μ ∧ (eLpNorm f 2 μ).toReal ≤ ∑ i ∈ I, (eLpNorm (H i) 2 μ).toReal := by
  have hsum : MemLp (fun x => ∑ i ∈ I, H i x) 2 μ := memLp_finsetSum I hH
  have hLp := hsum.mono' hf (Eventually.of_forall hdom)
  refine ⟨hLp,?_⟩
  have he : (fun x => ∑ i ∈ I, H i x) = ∑ i ∈ I, H i := by
    funext x
    simp only [Finset.sum_apply]
  have hn : eLpNorm f 2 μ ≤ ∑ i ∈ I, eLpNorm (H i) 2 μ := by
    apply (eLpNorm_mono_ae_real (Eventually.of_forall hdom)).trans
    rw [he]
    exact eLpNorm_sum_le (fun i hi => (hH i hi).aestronglyMeasurable) (by norm_num)
  have hr := ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr (fun i hi => (hH i hi).eLpNorm_ne_top)) hn
  rwa [ENNReal.toReal_sum (fun i hi => (hH i hi).eLpNorm_ne_top)] at hr

theorem clm_apply_memLp_and_bound
    (μ : Measure X) (σ : X → E) (f : E → V →L[ℝ] W) (g : E → V)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (n : ℕ)
    (hm : AEStronglyMeasurable (fun x => iteratedFDeriv ℝ n (fun y => f y (g y)) (σ x)) μ)
    (R B C : ℝ) (hR : 0 ≤ R) (hB : 0 ≤ B) (hC : 0 ≤ C) (d e : ℕ)
    (hb : ∀ j ≤ n, ∀ x, ‖iteratedFDeriv ℝ j f (σ x)‖ ≤ B*majorant R d j)
    (hLp : ∀ j ≤ n, MemLp (fun x => iteratedFDeriv ℝ j g (σ x)) 2 μ)
    (hNorm : ∀ j ≤ n,
      (eLpNorm (fun x => iteratedFDeriv ℝ j g (σ x)) 2 μ).toReal ≤ C*majorant R e j) :
    MemLp (fun x => iteratedFDeriv ℝ n (fun y => f y (g y)) (σ x)) 2 μ ∧
      (eLpNorm (fun x => iteratedFDeriv ℝ n (fun y => f y (g y)) (σ x)) 2 μ).toReal ≤
        (3*B*C)*majorant R (d+e) n := by
  let a : ℕ → ℝ := fun j => (n.choose j : ℝ)*(B*majorant R d j)
  let H : ℕ → X → ℝ := fun j x => a j*‖iteratedFDeriv ℝ (n-j) g (σ x)‖
  have ha (j : ℕ) : 0 ≤ a j :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hB (majorant_nonneg R hR d j))
  have hH (j : ℕ) (_hj : j ∈ Finset.range (n+1)) : MemLp (H j) 2 μ :=
    ((hLp (n-j) (Nat.sub_le n j)).norm).const_mul _
  have hdom (x : X) :
      ‖iteratedFDeriv ℝ n (fun y => f y (g y)) (σ x)‖ ≤ ∑ j ∈ Finset.range (n+1), H j x := by
    apply (norm_iteratedFDeriv_clm_apply hf hg (σ x) ENat.LEInfty.out).trans
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hb j (by simpa using (Nat.le_of_lt_succ (Finset.mem_range.mp hj))) x)
        (Nat.cast_nonneg _)) (norm_nonneg _)
  obtain ⟨hprod,hn⟩ := finite_domination μ (Finset.range (n+1)) _ hm H hH hdom
  refine ⟨hprod,hn.trans ?_⟩
  have hHnorm (j : ℕ) : (eLpNorm (H j) 2 μ).toReal =
      a j*(eLpNorm (fun x => iteratedFDeriv ℝ (n-j) g (σ x)) 2 μ).toReal := by
    have he : H j = a j • (fun x => ‖iteratedFDeriv ℝ (n-j) g (σ x)‖) := rfl
    rw [he,eLpNorm_const_smul,eLpNorm_norm,ENNReal.toReal_mul,toReal_enorm,Real.norm_of_nonneg (ha j)]
  simp_rw [hHnorm]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), a j*(C*majorant R e (n-j)) :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hNorm (n-j) (Nat.sub_le n j)) (ha j))
    _ = B*C*(∑ j ∈ Finset.range (n+1),
        (n.choose j : ℝ)*majorant R d j*majorant R e (n-j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [a]
      ring
    _ ≤ B*C*(3*majorant R (d+e) n) :=
      mul_le_mul_of_nonneg_left (majorant_convolution R hR n d e) (mul_nonneg hB hC)
    _ = _ := by ring

end EulerGevreyProductLp
end
end EulerChunkUnit


