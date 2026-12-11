-- Prove2me | Definitions.hex_c6.hex_40.Def_EulerChunk3641_019bz
-- name    : EulerChunk3641_019bz
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:22:11.854721+00:00
-- url     : https://prove2.me/theorems/c6404a1f-0aa2-5f37-856a-39471b93a9e4
-- title:
--   EulerChunk3641_019bz
-- statement:
--   EulerChunk3641_019bz is the next chunk of the Euler equation development (POST-SEQUENCE row119, order idx135, pred 019a row118), importing only the published server module Def_EulerChunk3641_019a (sole L1 SERVER; PUBLISHED run509 2nd poll, job 106a232d, tid 332a4617-ffff-55ff-ad4a-e7f728df947a, server sha 14d27a66 == posted). It carries the EulerChunkUnit sections verbatim from the canonical chunk_019bz modulo imports (105 canonical imports stripped, body byte-identical from first section; metadata FULL64==disk recomputed fresh gate509, sole-L1 header COMPLETE per keeper metadata). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_019a exactly as in 019a submit metadata run507; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate509 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019bz (8.3s) WALL 13.07s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted; sandbox-clear 0s cwd-scoped pgrep first), FULL64 recomputed fresh == keeper metadata handoffs/euler/019bz-successor/metadata.json (3a50ca5e). Gate order ...018g->019a->019bz, one step per run.

import Definitions.hex_33.hex_2a.Def_EulerChunk3641_019a

section EulerChunkUnit

/-! Periodicity of the prescribed velocity gives exact translation
equivariance of the constructed global flow, by ODE uniqueness. -/

noncomputable section

namespace EulerBoundedLipschitzFlow.Data

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  (V : EulerBoundedLipschitzFlow.Data E)

theorem flow_add_eq (c : E) (hc : ∀ t x, V.velocity t (x+c)=V.velocity t x)
    (s t : ℝ) (x : E) : V.flow s t (x+c)=V.flow s t x+c := by
  have h := V.flow_unique s (x+c) (fun r => V.flow s r x+c)
    (fun r => by simpa only [hc] using (V.flow_hasDerivAt s r x).add_const c)
    (by rw [V.flow_initial])
  exact (congrFun h t).symm

end EulerBoundedLipschitzFlow.Data
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual flow of a periodic cover velocity descends to a genuine
continuous cylinder flow with two-sided inverse. -/

noncomputable section

namespace EulerCylinderPeriodicFlow

open Set Function MeasureTheory EulerLiftedGradientSpace EulerCylinderCoverDescent

variable (P : ℝ) [Fact (0 < P)] (V : EulerBoundedLipschitzFlow.Data LiftTangent)
  (hV : ∀ (c : AddSubgroup.zmultiples P) t z,
    V.velocity t (z.1,(c : ℝ)+z.2)=V.velocity t z)

include hV in
omit [Fact (0 < P)] in
theorem flow_deck (s t : ℝ) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    V.flow s t (z.1,(c : ℝ)+z.2) = ((V.flow s t z).1,(c : ℝ)+(V.flow s t z).2) := by
  have shift (w : LiftTangent) : w+(0,(c : ℝ)) = (w.1,(c : ℝ)+w.2) := by
    apply Prod.ext <;> simp [add_comm]
  have hp : ∀ r w, V.velocity r (w+(0,(c : ℝ)))=V.velocity r w := by
    intro r w
    rw [shift]
    exact hV c r w
  simpa only [shift] using V.flow_add_eq (0,(c : ℝ)) hp s t z

def flow (s t : ℝ) : LiftDomain P → LiftDomain P := descendMap P (V.flow s t)

include hV in
theorem flow_cover (s t : ℝ) (z : LiftTangent) :
    flow P V s t (coveringMap P z) = coveringMap P (V.flow s t z) :=
  descendMap_cover P (V.flow s t) (flow_deck P V hV s t) z

include hV in
theorem flow_continuous (s t : ℝ) : Continuous (flow P V s t) :=
  descendMap_continuous P (V.flow s t) (flow_deck P V hV s t) (V.flowHomeomorph s t).continuous

include hV in
theorem flow_initial (s : ℝ) (q : LiftDomain P) : flow P V s s q=q := by
  obtain ⟨z,rfl⟩ := (coveringMap_isOpenQuotient P).surjective q
  rw [flow_cover P V hV,V.flow_initial]

include hV in
theorem flow_inverse (s t : ℝ) : Function.LeftInverse (flow P V t s) (flow P V s t) :=
  descendMap_leftInverse P (V.flow s t) (flow_deck P V hV s t)
    (V.flow t s) (flow_deck P V hV t s) (V.flow_inverse s t)

include hV in
theorem flow_cocycle (r s t : ℝ) (q : LiftDomain P) :
    flow P V s t (flow P V r s q)=flow P V r t q := by
  obtain ⟨z,rfl⟩ := (coveringMap_isOpenQuotient P).surjective q
  rw [flow_cover P V hV,flow_cover P V hV,flow_cover P V hV,V.flow_cocycle]

def flowHomeomorph (s t : ℝ) : LiftDomain P ≃ₜ LiftDomain P where
  toFun := flow P V s t
  invFun := flow P V t s
  left_inv := flow_inverse P V hV s t
  right_inv := flow_inverse P V hV t s
  continuous_toFun := flow_continuous P V hV s t
  continuous_invFun := flow_continuous P V hV t s

include hV in
theorem forward_joint_continuous : Continuous (fun z : ℝ × LiftDomain P => flow P V 0 z.1 z.2) := by
  have hf : Continuous (fun z : ℝ × LiftTangent => coveringMap P (V.forward z.1 z.2)) :=
    (coveringMap_isOpenQuotient P).continuous.comp V.forward_joint_continuous
  exact descend_joint_continuous P (fun t z => coveringMap P (V.forward t z)) hf
    (fun t => map_fiber_constant P (V.flow 0 t) (flow_deck P V hV 0 t))

include hV in
theorem backward_joint_continuous : Continuous (fun z : ℝ × LiftDomain P => flow P V z.1 0 z.2) := by
  have hf : Continuous (fun z : ℝ × LiftTangent => coveringMap P (V.backward z.1 z.2)) :=
    (coveringMap_isOpenQuotient P).continuous.comp V.backward_joint_continuous
  exact descend_joint_continuous P (fun t z => coveringMap P (V.backward t z)) hf
    (fun t => map_fiber_constant P (V.flow t 0) (flow_deck P V hV t 0))

include hV in
theorem flow_measurePreserving (s t : ℝ) (hf : MeasurePreserving (V.flow s t) volume volume) :
    MeasurePreserving (flow P V s t) (liftMeasure P) (liftMeasure P) :=
  descendMap_measurePreserving P (V.flow s t) (flow_deck P V hV s t) hf

end EulerCylinderPeriodicFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! A smooth periodic divergence-free cover velocity constructs an actual
volume-preserving cylinder flow with continuous inverse. -/

noncomputable section

namespace EulerSmoothCylinderFlow

open Set MeasureTheory EulerLiftedGradientSpace EulerSmoothBanachFlow

private local instance : Measure.IsAddHaarMeasure (volume : Measure LiftTangent) := by
  change Measure.IsAddHaarMeasure ((volume : Measure Vector3).prod (volume : Measure ℝ))
  infer_instance

variable (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
  (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hA : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A.field t (z.1,(c : ℝ)+z.2)=A.field t z)

include hA in
omit [Fact (0 < P)] in
theorem velocity_deck (c : AddSubgroup.zmultiples P) (t : ℝ) (z : LiftTangent) :
    (flowData T hT A).velocity t (z.1,(c : ℝ)+z.2)=(flowData T hT A).velocity t z :=
  hA c (projIcc 0 T hT t) z

def forward (t : ℝ) : LiftDomain P → LiftDomain P :=
  EulerCylinderPeriodicFlow.flow P (flowData T hT A) 0 t

def backward (t : ℝ) : LiftDomain P → LiftDomain P :=
  EulerCylinderPeriodicFlow.flow P (flowData T hT A) t 0

include hA in
theorem forward_cover (t : ℝ) (z : LiftTangent) :
    forward P T hT A t (coveringMap P z)=coveringMap P ((flowData T hT A).forward t z) :=
  EulerCylinderPeriodicFlow.flow_cover P (flowData T hT A) (velocity_deck P T hT A hA) 0 t z

include hA in
theorem backward_cover (t : ℝ) (z : LiftTangent) :
    backward P T hT A t (coveringMap P z)=coveringMap P ((flowData T hT A).backward t z) :=
  EulerCylinderPeriodicFlow.flow_cover P (flowData T hT A) (velocity_deck P T hT A hA) t 0 z

include hA in
theorem forward_joint_continuous : Continuous (Function.uncurry (forward P T hT A)) :=
  EulerCylinderPeriodicFlow.forward_joint_continuous P (flowData T hT A) (velocity_deck P T hT A hA)

include hA in
theorem backward_joint_continuous : Continuous (Function.uncurry (backward P T hT A)) :=
  EulerCylinderPeriodicFlow.backward_joint_continuous P (flowData T hT A) (velocity_deck P T hT A hA)

include hA in
theorem backward_forward (t : ℝ) : Function.LeftInverse (backward P T hT A t) (forward P T hT A t) :=
  EulerCylinderPeriodicFlow.flow_inverse P (flowData T hT A) (velocity_deck P T hT A hA) 0 t

include hA in
theorem forward_backward (t : ℝ) : Function.RightInverse (backward P T hT A t) (forward P T hT A t) :=
  EulerCylinderPeriodicFlow.flow_inverse P (flowData T hT A) (velocity_deck P T hT A hA) t 0

variable (hdiv : ∀ t x,
  LinearMap.trace ℝ LiftTangent (fderiv ℝ (A.field t : LiftTangent → LiftTangent) x).toLinearMap=0)

include hA hdiv in
theorem forward_measurePreserving (t : Icc (0 : ℝ) T) :
    MeasurePreserving (forward P T hT A t) (liftMeasure P) (liftMeasure P) :=
  EulerCylinderPeriodicFlow.flow_measurePreserving P (flowData T hT A) (velocity_deck P T hT A hA) 0 t
    (EulerSmoothBanachFlow.forward_measurePreserving T hT A hdiv volume t)

include hA hdiv in
theorem backward_measurePreserving (t : Icc (0 : ℝ) T) :
    MeasurePreserving (backward P T hT A t) (liftMeasure P) (liftMeasure P) :=
  EulerCylinderPeriodicFlow.flow_measurePreserving P (flowData T hT A) (velocity_deck P T hT A hA) t 0
    (EulerSmoothBanachFlow.backward_measurePreserving T hT A hdiv volume t)

end EulerSmoothCylinderFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual periodic displacement jets and their differentiated integral
equation. The real covering displacement is periodic, so its descent is
a vector-valued field, including its angular displacement component. -/

noncomputable section

namespace EulerSmoothCylinderFlow

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderCoverDescent
  EulerSmoothBanachFlow EulerFinitePathTensor EulerVolterraConvolution
open scoped ContDiff Interval

private local instance (n : ℕ) : MeasurableSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := borel _
private local instance (n : ℕ) : BorelSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := ⟨rfl⟩

variable (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
  (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hA : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A.field t (z.1,(c : ℝ)+z.2)=A.field t z)

def velocityCover (t : ℝ) : LiftTangent → LiftTangent := A.field (projIcc 0 T hT t)

def forwardCover (t : ℝ) : LiftTangent → LiftTangent :=
  (flowData T hT A).forward (projIcc 0 T hT t)

include hA in
omit [Fact (0 < P)] in
theorem forwardCover_deck (t : ℝ) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    forwardCover T hT A t (z.1,(c : ℝ)+z.2) =
      ((forwardCover T hT A t z).1,(c : ℝ)+(forwardCover T hT A t z).2) :=
  EulerCylinderPeriodicFlow.flow_deck P (flowData T hT A) (velocity_deck P T hT A hA)
    0 (projIcc 0 T hT t) c z

include hA in
omit [Fact (0 < P)] in
theorem coverDisplacement_deck (t : ℝ) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    EulerSmoothBanachFlow.displacement T hT A t (z.1,(c : ℝ)+z.2) =
      EulerSmoothBanachFlow.displacement T hT A t z := by
  change forwardCover T hT A t (z.1,(c : ℝ)+z.2)-(z.1,(c : ℝ)+z.2) =
    forwardCover T hT A t z-z
  rw [forwardCover_deck P T hT A hA]
  apply Prod.ext <;> simp

def displacement (t : ℝ) : LiftDomain P → LiftTangent :=
  descend P (EulerSmoothBanachFlow.displacement T hT A t)

def displacementJet (t : ℝ) (q : LiftDomain P) (n : ℕ) : LiftTangent [×n]→L[ℝ] LiftTangent :=
  jetSeries P (EulerSmoothBanachFlow.displacement T hT A t) q n

def compositionJet (t : ℝ) (q : LiftDomain P) (n : ℕ) : LiftTangent [×n]→L[ℝ] LiftTangent :=
  (jetSeries P (velocityCover T hT A t) (forward P T hT A (projIcc 0 T hT t) q)).taylorComp
    (jetSeries P (forwardCover T hT A t) q) n

include hA in
theorem displacement_cover (t : ℝ) (z : LiftTangent) :
    displacement P T hT A t (coveringMap P z)=EulerSmoothBanachFlow.displacement T hT A t z :=
  descend_cover P _ (fiber_constant_of_deck P _ (coverDisplacement_deck P T hT A hA t)) z

include hA in
theorem displacement_smooth (t : ℝ) (q : LiftDomain P) :
    ContDiff ℝ ∞ (EulerMetricTransport.localFieldLift P (displacement P T hT A t) q) :=
  descend_smooth P _ (coverDisplacement_deck P T hT A hA t)
    (EulerSmoothBanachFlow.displacement_contDiff T hT A t) q

include hA in
theorem displacementJet_local (t : ℝ) (q : LiftDomain P) (n : ℕ) :
    displacementJet P T hT A t q n =
      iteratedFDeriv ℝ n (EulerMetricTransport.localFieldLift P (displacement P T hT A t) q) 0 :=
  jetSeries_eq_local P _ (coverDisplacement_deck P T hT A hA t) q n

include hA in
theorem compositionJet_eq (t : ℝ) (q : LiftDomain P) (n : ℕ) :
    compositionJet P T hT A t q n =
      iteratedFDeriv ℝ n (velocityCover T hT A t ∘ forwardCover T hT A t) (sectionPoint P q) := by
  exact (jetSeries_comp P (velocityCover T hT A t)
    (fun c z => hA c (projIcc 0 T hT t) z) (forwardCover T hT A t)
    (A.smooth _) (forward_contDiff T hT A _) q n).symm

include hA in
theorem compositionJet_path (t : ℝ) (q : LiftDomain P) (n : ℕ) :
    compositionJet P T hT A t q n =
      extendPath T hT (velocityJetPath T hT A n (sectionPoint P q)) t := by
  rw [compositionJet_eq P T hT A hA]
  exact (velocityJetPath_apply T hT A n (sectionPoint P q) (projIcc 0 T hT t)).symm

theorem displacementJet_path (t : ℝ) (q : LiftDomain P) (n : ℕ) :
    displacementJet P T hT A t q n =
      extendPath T hT (displacementJetPath T hT A n (sectionPoint P q)) t :=
  (displacementJetPath_apply T hT A n (sectionPoint P q) t).symm

include hA in
theorem displacementJet_integral (t : Icc (0 : ℝ) T) (q : LiftDomain P) (n : ℕ) :
    displacementJet P T hT A t q n = ∫ s in (0 : ℝ)..(t : ℝ), compositionJet P T hT A s q n := by
  rw [displacementJet_path,displacementJetPath_integral]
  simp only [extendPath,projIcc_of_mem hT t.property,EulerContinuousTimeIntegral.integral_apply,
    EulerContinuousTimeIntegral.realIntegral]
  apply intervalIntegral.integral_congr
  intro s _
  exact (compositionJet_path P T hT A hA s q n).symm

omit [Fact (0 < P)] in
theorem velocityJetPath_label_continuous (n : ℕ) :
    Continuous (velocityJetPath T hT A n) :=
  (tensorPathMap n).continuous.comp
    (ContDiff.continuous_iteratedFDeriv ENat.LEInfty.out (velocityFamily_contDiff T hT A))

omit [Fact (0 < P)] in
theorem displacementJetPath_label_continuous (n : ℕ) :
    Continuous (displacementJetPath T hT A n) :=
  (tensorPathMap n).continuous.comp
    (ContDiff.continuous_iteratedFDeriv ENat.LEInfty.out (displacementFamily_contDiff T hT A))

include hA in
theorem compositionJet_joint_measurable (n : ℕ) :
    Measurable (fun z : ℝ × LiftDomain P => compositionJet P T hT A z.1 z.2 n) := by
  have hc : Continuous (fun z : ℝ × LiftTangent =>
      extendPath T hT (velocityJetPath T hT A n z.2) z.1) :=
    ((velocityJetPath_label_continuous T hT A n).comp continuous_snd).eval
      (continuous_projIcc.comp continuous_fst)
  have hm := hc.measurable.comp (measurable_fst.prodMk
    ((sectionPoint_measurable P).comp measurable_snd))
  simpa only [compositionJet_path P T hT A hA,Function.comp_def] using hm

theorem displacementJet_joint_measurable (n : ℕ) :
    Measurable (fun z : ℝ × LiftDomain P => displacementJet P T hT A z.1 z.2 n) := by
  have hc : Continuous (fun z : ℝ × LiftTangent =>
      extendPath T hT (displacementJetPath T hT A n z.2) z.1) :=
    ((displacementJetPath_label_continuous T hT A n).comp continuous_snd).eval
      (continuous_projIcc.comp continuous_fst)
  have hm := hc.measurable.comp (measurable_fst.prodMk
    ((sectionPoint_measurable P).comp measurable_snd))
  simpa only [displacementJet_path,Function.comp_def] using hm

end EulerSmoothCylinderFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! The L² composition estimate over an arbitrary measure space.  This
version allows the base to be a periodic cylinder while the derivatives
are tensors on its Euclidean cover.  The output is the literal finite
Taylor composition of the given jets. -/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace EulerGevreyJetCompositionLp

open EulerGevreyComposition EulerGevreyCompositionLp

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem taylorComp_partition_bound
    (P : FormalMultilinearSeries ℝ E E) (Q : FormalMultilinearSeries ℝ E F)
    (n : ℕ) (B R : ℝ)
    (hP : ∀ j, 0 < j → j ≤ n → ‖P j‖ ≤ B*R^j*(j.factorial : ℝ)^2) :
    ‖Q.taylorComp P n‖ ≤ ∑ c : OrderedFinpartition n, innerPartitionBound B R c*‖Q c.length‖ := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro c _
  calc
    _ ≤ ‖Q c.length‖*∏ i, ‖P (c.partSize i)‖ := c.norm_compAlongOrderedFinpartition_le _ _
    _ ≤ ‖Q c.length‖*innerPartitionBound B R c := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact Finset.prod_le_prod (fun i _ => norm_nonneg _)
        (fun i _ => hP _ (c.partSize_pos i) (c.partSize_le i))
    _ = _ := mul_comm _ _

/-- Outer tensors are transported in L² by the actual measure-preserving
map; only the positive inner tensors use uniform bounds. -/
theorem composition_memLp_and_bound
    (μ : Measure X) (φ : X → X) (hφ : MeasurePreserving φ μ μ)
    (P : X → FormalMultilinearSeries ℝ E E) (Q : X → FormalMultilinearSeries ℝ E F)
    (n : ℕ)
    (hcomp : AEStronglyMeasurable (fun x => (Q (φ x)).taylorComp (P x) n) μ)
    (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hQLp : ∀ j ≤ n, MemLp (fun x => Q x j) 2 μ)
    (hQ : ∀ j ≤ n, (eLpNorm (fun x => Q x j) 2 μ).toReal ≤ A*S^j*(j.factorial : ℝ)^2)
    (hP : ∀ j, 0 < j → j ≤ n → ∀ x, ‖P x j‖ ≤ B*R^j*(j.factorial : ℝ)^2) :
    MemLp (fun x => (Q (φ x)).taylorComp (P x) n) 2 μ ∧
      (eLpNorm (fun x => (Q (φ x)).taylorComp (P x) n) 2 μ).toReal ≤
        A*(R*(B*S+2))^n*(n.factorial : ℝ)^2 := by
  let H : OrderedFinpartition n → X → ℝ := fun c x =>
    innerPartitionBound B R c*‖Q (φ x) c.length‖
  have hHpos (c : OrderedFinpartition n) (x : X) : 0 ≤ H c x :=
    mul_nonneg (innerPartitionBound_nonneg B R hB hR c) (norm_nonneg _)
  have hHLp (c : OrderedFinpartition n) : MemLp (H c) 2 μ :=
    (((hQLp c.length c.length_le).norm).comp_measurePreserving hφ).const_mul _
  have hsumLp : MemLp (fun x => ∑ c : OrderedFinpartition n, H c x) 2 μ :=
    memLp_finsetSum _ (fun c _ => hHLp c)
  have hdom (x : X) : ‖(Q (φ x)).taylorComp (P x) n‖ ≤ ∑ c : OrderedFinpartition n, H c x :=
    taylorComp_partition_bound (P x) (Q (φ x)) n B R (fun j hj hjn => hP j hj hjn x)
  have hcompLp : MemLp (fun x => (Q (φ x)).taylorComp (P x) n) 2 μ := by
    apply hsumLp.of_le hcomp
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
  have hLpNorm : eLpNorm (fun x => (Q (φ x)).taylorComp (P x) n) 2 μ ≤
      ∑ c : OrderedFinpartition n, eLpNorm (H c) 2 μ := by
    apply (eLpNorm_mono_ae_real (Filter.Eventually.of_forall hdom)).trans
    rw [he]
    exact hsumNorm
  have hreal := ENNReal.toReal_mono
    (ENNReal.sum_ne_top.mpr (fun c _ => (hHLp c).eLpNorm_ne_top)) hLpNorm
  rw [ENNReal.toReal_sum (fun c _ => (hHLp c).eLpNorm_ne_top)] at hreal
  have hHnorm (c : OrderedFinpartition n) :
      (eLpNorm (H c) 2 μ).toReal = innerPartitionBound B R c*
        (eLpNorm (fun x => Q x c.length) 2 μ).toReal := by
    have hfun : H c = innerPartitionBound B R c • ((fun y => ‖Q y c.length‖) ∘ φ) := rfl
    rw [hfun, eLpNorm_const_smul,
      eLpNorm_comp_measurePreserving (hQLp c.length c.length_le).aestronglyMeasurable.norm hφ,
      eLpNorm_norm, ENNReal.toReal_mul, toReal_enorm,
      Real.norm_of_nonneg (innerPartitionBound_nonneg B R hB hR c)]
  simp_rw [hHnorm] at hreal
  calc
    _ ≤ ∑ c : OrderedFinpartition n, innerPartitionBound B R c*
        (eLpNorm (fun x => Q x c.length) 2 μ).toReal := hreal
    _ ≤ ∑ c : OrderedFinpartition n, innerPartitionBound B R c*
        (A*S^c.length*(c.length.factorial : ℝ)^2) := by
      exact Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left
        (hQ c.length c.length_le) (innerPartitionBound_nonneg B R hB hR c)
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

end EulerGevreyJetCompositionLp
end
end EulerChunkUnit

section EulerChunkUnit

/-! The all-order L² step for a volume-preserving flow.  The spatial base
may be a periodic cylinder.  The output is the actual time integral of
the finite Taylor composition; identifying it with the displacement jet
uses the already constructed flow's differentiated integral equation. -/

noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal Interval

namespace EulerGevreyFlowLpIntegration

variable {X E F : Type*} [MeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Uniform positive inner-jet bounds and the outer L² bounds imply an
L² bound for the actual integrated composition at every finite order. -/
theorem integrated_composition_bound
    (T : ℝ) (hT : 0 ≤ T) (μ : Measure X) [SFinite μ]
    (φ : ℝ → X → X) (hφ : ∀ t ∈ Icc 0 T, MeasurePreserving (φ t) μ μ)
    (P : ℝ → X → FormalMultilinearSeries ℝ E E)
    (Q : ℝ → X → FormalMultilinearSeries ℝ E F) (n : ℕ)
    (hm : AEStronglyMeasurable
      (fun p : ℝ × X => (Q p.1 (φ p.1 p.2)).taylorComp (P p.1 p.2) n)
      ((volume.restrict (Icc 0 T)).prod μ))
    (A B R S : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hR : 0 ≤ R) (hS : 0 ≤ S)
    (hQLp : ∀ t ∈ Icc 0 T, ∀ j ≤ n, MemLp (fun x => Q t x j) 2 μ)
    (hQ : ∀ t ∈ Icc 0 T, ∀ j ≤ n,
      (eLpNorm (fun x => Q t x j) 2 μ).toReal ≤ A*S^j*(j.factorial : ℝ)^2)
    (hP : ∀ t ∈ Icc 0 T, ∀ j, 0 < j → j ≤ n → ∀ x,
      ‖P t x j‖ ≤ B*R^j*(j.factorial : ℝ)^2) :
    MemLp (fun x => ∫ t in 0..T, (Q t (φ t x)).taylorComp (P t x) n) 2 μ ∧
      (eLpNorm (fun x => ∫ t in 0..T, (Q t (φ t x)).taylorComp (P t x) n) 2 μ).toReal ≤
        T*A*(R*(B*S+2))^n*(n.factorial : ℝ)^2 := by
  let C := A*(R*(B*S+2))^n*(n.factorial : ℝ)^2
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hbound : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      MemLp (fun x => (Q t (φ t x)).taylorComp (P t x) n) 2 μ ∧
        (eLpNorm (fun x => (Q t (φ t x)).taylorComp (P t x) n) 2 μ).toReal ≤ C := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hm.prodMk_left] with t ht hmt
    exact EulerGevreyJetCompositionLp.composition_memLp_and_bound μ (φ t) (hφ t ht)
      (P t) (Q t) n hmt A B R S hA hB hR hS (hQLp t ht) (hQ t ht) (hP t ht)
  obtain ⟨hLp,hNorm⟩ := EulerLpParameterIntegral.intervalIntegral_memLp_and_bound
    T hT μ (fun p : ℝ × X => (Q p.1 (φ p.1 p.2)).taylorComp (P p.1 p.2) n) hm C hC hbound
  refine ⟨hLp,hNorm.trans_eq ?_⟩
  dsimp [C]
  ring

end EulerGevreyFlowLpIntegration
end
end EulerChunkUnit


