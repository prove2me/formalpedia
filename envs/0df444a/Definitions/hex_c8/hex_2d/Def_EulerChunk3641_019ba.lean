-- Prove2me | Definitions.hex_c8.hex_2d.Def_EulerChunk3641_019ba
-- name    : EulerChunk3641_019ba
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:27:02.4526+00:00
-- url     : https://prove2.me/theorems/c82de052-114a-5c17-8597-5f80868abdcc
-- title:
--   EulerChunk3641_019ba
-- statement:
--   EulerChunk3641_019ba is the next chunk of the Euler equation development (POST-SEQUENCE row120, order idx136, pred 019bz row119), importing only the published server module Def_EulerChunk3641_019bz (sole L1 SERVER; PUBLISHED run510 1st poll, job 6990338c, tid c6404a1f-0aa2-5f37-856a-39471b93a9e4, server sha 3a50ca5e == posted). It carries the EulerChunkUnit sections verbatim from the canonical chunk_019ba modulo imports (106 canonical imports stripped incl trailing trap lines 106-107, body byte-identical from first section line108; metadata FULL64==disk recomputed fresh gate510, sole-L1 header COMPLETE per keeper/staging metadata: olean-deleted fresh build EXIT0 genuine Built 9.4s). Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_EulerChunk3641_019bz exactly as in 019bz submit metadata run509; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/axiom absent); gate510 own olean-deleted rebuild EXIT0 Built Definitions.Def_EulerChunk3641_019ba (9.2s) WALL 10.36s <=120s pinned v4.33.1 shared-cache euler-chunk sandbox (sandbox file byte-identical to staged successor, sha asserted; sandbox-clear 0s cwd-scoped pgrep first), FULL64 recomputed fresh == keeper metadata handoffs/euler/019ba-successor/metadata.json (03286e01). Gate order ...019a->019bz->019ba, one step per run.

import Definitions.hex_c6.hex_40.Def_EulerChunk3641_019bz

section EulerChunkUnit

/-! The actual periodic flow displacement has simultaneous uniform and
L² Gevrey bounds. The L² estimate uses the cylinder's own Haar measure
and the differentiated equation of the constructed flow. -/

noncomputable section

namespace EulerSmoothCylinderFlow

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderCoverDescent
  EulerSmoothBanachFlow EulerSmoothFlowGevrey
open scoped ContDiff Interval BoundedContinuousFunction

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent [×n]→L[ℝ] LiftTangent) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := inferInstance
private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : MeasurableSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := borel _
private local instance (n : ℕ) : BorelSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := ⟨rfl⟩
private local instance (n : ℕ) : FiniteDimensional ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := by
  let J : (LiftTangent [×n]→L[ℝ] LiftTangent) →ₗ[ℝ]
      MultilinearMap ℝ (fun _ : Fin n => LiftTangent) LiftTangent :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective J ContinuousMultilinearMap.toMultilinearMap_injective

variable (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
  (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hA : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A.field t (z.1,(c : ℝ)+z.2)=A.field t z)

theorem displacementJet_bound (B R : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ) (t : Icc (0 : ℝ) T) (q : LiftDomain P) :
    ‖displacementJet P T hT A t q n‖ ≤ B*(t : ℝ)*(4*R)^n*(n.factorial : ℝ)^2 :=
  EulerSmoothFlowGevrey.displacement_bound T hT A B R hB hR hsmall hb
    n t t.property (sectionPoint P q)

variable (hdiv : ∀ t x,
  LinearMap.trace ℝ LiftTangent (fderiv ℝ (A.field t : LiftTangent → LiftTangent) x).toLinearMap=0)

include hA hdiv in
theorem compositionJet_memLp_and_bound (B R C S : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ)
    (hLp : ∀ t : Icc (0 : ℝ) T, ∀ j ≤ n,
      MemLp (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q j) 2 (liftMeasure P))
    (hNorm : ∀ t : Icc (0 : ℝ) T, ∀ j ≤ n,
      (eLpNorm (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q j)
        2 (liftMeasure P)).toReal ≤ C*S^j*(j.factorial : ℝ)^2)
    (t : ℝ) :
    MemLp (fun q => compositionJet P T hT A t q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q => compositionJet P T hT A t q n) 2 (liftMeasure P)).toReal ≤
        C*(flowRadius B R T S)^n*(n.factorial : ℝ)^2 := by
  apply EulerGevreyJetCompositionLp.composition_memLp_and_bound (liftMeasure P)
    (forward P T hT A (projIcc 0 T hT t))
    (forward_measurePreserving P T hT A hA hdiv (projIcc 0 T hT t))
    (jetSeries P (forwardCover T hT A t)) (jetSeries P (velocityCover T hT A t)) n
    ((compositionJet_joint_measurable P T hT A hA n).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    C (1+B*T) (4*R+1) S hC (by positivity) (by positivity) hS
  · exact hLp (projIcc 0 T hT t)
  · exact hNorm (projIcc 0 T hT t)
  · intro j hj _ q
    exact forward_positive_bound T hT A B R hB hR hsmall hb j hj
      (projIcc 0 T hT t) (sectionPoint P q)

include hA hdiv in
theorem displacementJet_memLp_and_bound (B R C S : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ)
    (hLp : ∀ t : Icc (0 : ℝ) T, ∀ j ≤ n,
      MemLp (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q j) 2 (liftMeasure P))
    (hNorm : ∀ t : Icc (0 : ℝ) T, ∀ j ≤ n,
      (eLpNorm (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q j)
        2 (liftMeasure P)).toReal ≤ C*S^j*(j.factorial : ℝ)^2)
    (t : Icc (0 : ℝ) T) :
    MemLp (fun q => displacementJet P T hT A t q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q => displacementJet P T hT A t q n) 2 (liftMeasure P)).toReal ≤
        (t : ℝ)*C*(flowRadius B R T S)^n*(n.factorial : ℝ)^2 := by
  have hm := (compositionJet_joint_measurable P T hT A hA n).aestronglyMeasurable
    (μ := (volume.restrict (Icc 0 (t : ℝ))).prod (liftMeasure P))
  have hi := EulerGevreyFlowLpIntegration.integrated_composition_bound (t : ℝ) t.property.1
    (liftMeasure P) (fun s => forward P T hT A (projIcc 0 T hT s))
    (fun s _ => forward_measurePreserving P T hT A hA hdiv (projIcc 0 T hT s))
    (fun s => jetSeries P (forwardCover T hT A s))
    (fun s => jetSeries P (velocityCover T hT A s)) n hm
    C (1+B*T) (4*R+1) S hC (by positivity) (by positivity) hS
    (fun s _ => hLp (projIcc 0 T hT s)) (fun s _ => hNorm (projIcc 0 T hT s))
    (fun s _ j hj _ q => forward_positive_bound T hT A B R hB hR hsmall hb j hj
      (projIcc 0 T hT s) (sectionPoint P q))
  have he : (fun q => ∫ s in (0 : ℝ)..(t : ℝ), compositionJet P T hT A s q n) =
      fun q => displacementJet P T hT A t q n :=
    funext (fun q => (displacementJet_integral P T hT A hA t q n).symm)
  change MemLp (fun q => ∫ s in (0 : ℝ)..(t : ℝ), compositionJet P T hT A s q n)
      2 (liftMeasure P) ∧
    (eLpNorm (fun q => ∫ s in (0 : ℝ)..(t : ℝ), compositionJet P T hT A s q n)
      2 (liftMeasure P)).toReal ≤ (t : ℝ)*C*(flowRadius B R T S)^n*(n.factorial : ℝ)^2 at hi
  rwa [he] at hi

end EulerSmoothCylinderFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! Actual L² composition of any smooth periodic field with the
constructed cylinder flow. The outer amplitude is retained. -/

noncomputable section

namespace EulerSmoothCylinderFlow

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderCoverDescent
  EulerSmoothBanachFlow EulerSmoothFlowGevrey
open scoped ContDiff BoundedContinuousFunction

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : MeasurableSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := borel _
private local instance (n : ℕ) : BorelSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := ⟨rfl⟩
private local instance (n : ℕ) : FiniteDimensional ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := by
  let J : (LiftTangent [×n]→L[ℝ] LiftTangent) →ₗ[ℝ]
      MultilinearMap ℝ (fun _ : Fin n => LiftTangent) LiftTangent :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective J ContinuousMultilinearMap.toMultilinearMap_injective

variable (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
  (A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hA : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A.field t (z.1,(c : ℝ)+z.2)=A.field t z)
  (hdiv : ∀ t x,
    LinearMap.trace ℝ LiftTangent (fderiv ℝ (A.field t : LiftTangent → LiftTangent) x).toLinearMap=0)

include hA hdiv in
theorem composeJet_memLp_and_bound
    (f : LiftTangent → LiftTangent) (hf : ContDiff ℝ ∞ f)
    (hperiod : ∀ (c : AddSubgroup.zmultiples P) z, f (z.1,(c : ℝ)+z.2)=f z)
    (B R C S : ℝ) (hB : 0 ≤ B) (hR : 0 < R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (n : ℕ)
    (hLp : ∀ j ≤ n, MemLp (fun q => jetSeries P f q j) 2 (liftMeasure P))
    (hNorm : ∀ j ≤ n,
      (eLpNorm (fun q => jetSeries P f q j) 2 (liftMeasure P)).toReal ≤ C*S^j*(j.factorial : ℝ)^2)
    (t : Icc (0 : ℝ) T) :
    MemLp (fun q => jetSeries P (f ∘ (flowData T hT A).forward t) q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q => jetSeries P (f ∘ (flowData T hT A).forward t) q n)
        2 (liftMeasure P)).toReal ≤ C*(flowRadius B R T S)^n*(n.factorial : ℝ)^2 := by
  have he : (fun q => jetSeries P (f ∘ (flowData T hT A).forward t) q n) =
      fun q => (jetSeries P f (forward P T hT A t q)).taylorComp
        (jetSeries P ((flowData T hT A).forward t) q) n :=
    funext (fun q => jetSeries_comp P f hperiod ((flowData T hT A).forward t)
      hf (forward_contDiff T hT A t) q n)
  have hm : AEStronglyMeasurable
      (fun q => jetSeries P (f ∘ (flowData T hT A).forward t) q n) (liftMeasure P) :=
    (((hf.comp (forward_contDiff T hT A t)).continuous_iteratedFDeriv
      (m := n) ENat.LEInfty.out).measurable.comp (sectionPoint_measurable P)).aestronglyMeasurable
  rw [he] at hm ⊢
  apply EulerGevreyJetCompositionLp.composition_memLp_and_bound (liftMeasure P)
    (forward P T hT A t) (forward_measurePreserving P T hT A hA hdiv t)
    (jetSeries P ((flowData T hT A).forward t)) (jetSeries P f) n hm
    C (1+B*T) (4*R+1) S hC (by positivity) (by positivity) hS hLp hNorm
  intro j hj _ q
  exact forward_positive_bound T hT A B R hB hR hsmall hb j hj t (sectionPoint P q)

end EulerSmoothCylinderFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual material acceleration has cylinder L² bounds with the
small source amplitudes retained. The product term uses one bounded
derivative coefficient and one L² velocity factor. -/

noncomputable section

namespace EulerSmoothCylinderFlow

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderCoverDescent
  EulerSmoothBanachFlow EulerSmoothFlowGevrey EulerGevrey EulerOperatorGevreyCalculus
open scoped ContDiff BoundedContinuousFunction ENNReal

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : MeasurableSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := borel _
private local instance (n : ℕ) : BorelSpace (LiftTangent [×n]→L[ℝ] LiftTangent) := ⟨rfl⟩
private local instance (n : ℕ) : FiniteDimensional ℝ (LiftTangent [×n]→L[ℝ] LiftTangent) := by
  let J : (LiftTangent [×n]→L[ℝ] LiftTangent) →ₗ[ℝ]
      MultilinearMap ℝ (fun _ : Fin n => LiftTangent) LiftTangent :=
    ContinuousMultilinearMap.toMultilinearMapLinear
  exact FiniteDimensional.of_injective J ContinuousMultilinearMap.toMultilinearMap_injective

variable (P T : ℝ) [Fact (0 < P)]
  (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)

def accelerationLpRadius (R S S₁ : ℝ) : ℝ := 4*R+S+S₁

theorem accelerationField_memLp_and_bound (B R C S C₁ S₁ : ℝ)
    (hB : 0 ≤ B) (hR : 0 ≤ R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hC₁ : 0 ≤ C₁) (hS₁ : 0 ≤ S₁)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (hLp : ∀ (t : Icc (0 : ℝ) T) j,
      MemLp (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q j) 2 (liftMeasure P))
    (hNorm : ∀ (t : Icc (0 : ℝ) T) j,
      (eLpNorm (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q j)
        2 (liftMeasure P)).toReal ≤ C*S^j*(j.factorial : ℝ)^2)
    (hLp₁ : ∀ (t : Icc (0 : ℝ) T) j,
      MemLp (fun q => jetSeries P (A₁.field t : LiftTangent → LiftTangent) q j) 2 (liftMeasure P))
    (hNorm₁ : ∀ (t : Icc (0 : ℝ) T) j,
      (eLpNorm (fun q => jetSeries P (A₁.field t : LiftTangent → LiftTangent) q j)
        2 (liftMeasure P)).toReal ≤ C₁*S₁^j*(j.factorial : ℝ)^2)
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    MemLp (fun q => jetSeries P (accelerationField T A A₁ t) q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q => jetSeries P (accelerationField T A A₁ t) q n)
        2 (liftMeasure P)).toReal ≤
          (C₁+3*B*R*C)*(accelerationLpRadius R S S₁)^n*(n.factorial : ℝ)^2 := by
  let U := accelerationLpRadius R S S₁
  have hU : 0 ≤ U := by dsimp [U,accelerationLpRadius]; positivity
  have hRU : 4*R ≤ U := by dsimp [U,accelerationLpRadius]; linarith
  have hSU : S ≤ U := by dsimp [U,accelerationLpRadius]; linarith
  have hS₁U : S₁ ≤ U := by dsimp [U,accelerationLpRadius]; linarith
  let f : LiftTangent → LiftTangent →L[ℝ] LiftTangent := fderiv ℝ (A.field t : LiftTangent → LiftTangent)
  let g : LiftTangent → LiftTangent := A.field t
  have hf : ContDiff ℝ ∞ f := (A.smooth t).fderiv_right (m := ∞) (by simp)
  have hg : ContDiff ℝ ∞ g := A.smooth t
  have hfB (j : ℕ) (q : LiftDomain P) :
      ‖iteratedFDeriv ℝ j f (sectionPoint P q)‖ ≤ (B*R)*majorant U 0 j := by
    rw [norm_iteratedFDeriv_fderiv]
    have h := field_jet_bound T A B R hb (j+1) t (sectionPoint P q)
    calc
      _ ≤ B*majorant R 1 j := by simpa only [majorant,mul_assoc] using h
      _ ≤ B*(R*majorant (4*R) 0 j) :=
        mul_le_mul_of_nonneg_left (majorant_one_le_radius_four R hR j) hB
      _ ≤ (B*R)*majorant U 0 j := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left (majorant_radius_mono (4*R) U (by positivity) hRU 0 j)
          (mul_nonneg hB hR)
  have hgC (j : ℕ) :
      (eLpNorm (fun q => iteratedFDeriv ℝ j g (sectionPoint P q)) 2 (liftMeasure P)).toReal ≤
        C*majorant U 0 j := by
    calc
      _ ≤ C*S^j*(j.factorial : ℝ)^2 := hNorm t j
      _ = C*majorant S 0 j := by simp only [majorant,Nat.add_zero,mul_assoc]
      _ ≤ C*majorant U 0 j :=
        mul_le_mul_of_nonneg_left (majorant_radius_mono S U hS hSU 0 j) hC
  have hm : AEStronglyMeasurable
      (fun q => iteratedFDeriv ℝ n (fun y => f y (g y)) (sectionPoint P q)) (liftMeasure P) :=
    (((hf.clm_apply hg).continuous_iteratedFDeriv (m := n) ENat.LEInfty.out).measurable.comp
      (sectionPoint_measurable P)).aestronglyMeasurable
  obtain ⟨hp,hn⟩ := EulerGevreyProductLp.clm_apply_memLp_and_bound (liftMeasure P) (sectionPoint P)
    f g hf hg n hm U (B*R) C hU (mul_nonneg hB hR) hC 0 0
    (fun j _ => hfB j) (fun j _ => hLp t j) (fun j _ => hgC j)
  let v : LiftDomain P → LiftTangent [×n]→L[ℝ] LiftTangent :=
    fun q => jetSeries P (A₁.field t : LiftTangent → LiftTangent) q n
  let w : LiftDomain P → LiftTangent [×n]→L[ℝ] LiftTangent :=
    fun q => iteratedFDeriv ℝ n (fun y => f y (g y)) (sectionPoint P q)
  have he : (fun q => jetSeries P (accelerationField T A A₁ t) q n) = v+w := by
    funext q
    exact fun_iteratedFDeriv_add_apply ((A₁.smooth t).contDiffAt.of_le ENat.LEInfty.out)
      ((hf.clm_apply hg).contDiffAt.of_le ENat.LEInfty.out)
  have hv : MemLp v 2 (liftMeasure P) := hLp₁ t n
  have hw : MemLp w 2 (liftMeasure P) := hp
  let H : Fin 2 → LiftDomain P → ℝ := fun i q => if i=0 then ‖v q‖ else ‖w q‖
  have hH (i : Fin 2) : MemLp (H i) 2 (liftMeasure P) := by
    fin_cases i
    · exact hv.norm
    · exact hw.norm
  have hmacc : AEStronglyMeasurable
      (fun q => jetSeries P (accelerationField T A A₁ t) q n) (liftMeasure P) :=
    (((accelerationField_contDiff T A A₁ t).continuous_iteratedFDeriv (m := n) ENat.LEInfty.out).measurable.comp
      (sectionPoint_measurable P)).aestronglyMeasurable
  have hdom (q : LiftDomain P) : ‖jetSeries P (accelerationField T A A₁ t) q n‖ ≤
      ∑ i : Fin 2, H i q := by
    rw [congrFun he q]
    simpa only [Fin.sum_univ_two,H,ite_true,Fin.isValue,one_ne_zero,ite_false,Pi.add_apply]
      using norm_add_le (v q) (w q)
  obtain ⟨hacc,hreal⟩ := EulerGevreyProductLp.finite_domination (liftMeasure P) Finset.univ
    (fun q => jetSeries P (accelerationField T A A₁ t) q n) hmacc H (fun i _ => hH i) hdom
  refine ⟨hacc,?_⟩
  have hreal' : (eLpNorm (fun q => jetSeries P (accelerationField T A A₁ t) q n)
      2 (liftMeasure P)).toReal ≤ (eLpNorm v 2 (liftMeasure P)).toReal+(eLpNorm w 2 (liftMeasure P)).toReal := by
    simpa only [Fin.sum_univ_two,H,ite_true,Fin.isValue,one_ne_zero,ite_false,eLpNorm_norm] using hreal
  have hn₁ : (eLpNorm v 2 (liftMeasure P)).toReal ≤ C₁*majorant U 0 n := by
    apply (hNorm₁ t n).trans
    simpa only [majorant,Nat.add_zero,mul_assoc] using
      mul_le_mul_of_nonneg_left (majorant_radius_mono S₁ U hS₁ hS₁U 0 n) hC₁
  exact hreal'.trans ((add_le_add hn₁ hn).trans_eq (by
    simp only [majorant,Nat.add_zero]; dsimp [U]; ring))

variable (hA : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A.field t (z.1,(c : ℝ)+z.2)=A.field t z)
  (hA₁ : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A₁.field t (z.1,(c : ℝ)+z.2)=A₁.field t z)

include hA hA₁ in
omit [Fact (0 < P)] in
theorem accelerationField_deck (t : Icc (0 : ℝ) T) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    accelerationField T A A₁ t (z.1,(c : ℝ)+z.2)=accelerationField T A A₁ t z := by
  have hd : fderiv ℝ (A.field t : LiftTangent → LiftTangent) (z.1,(c : ℝ)+z.2) =
      fderiv ℝ (A.field t : LiftTangent → LiftTangent) z := by
    apply ContinuousLinearMap.ext
    intro v
    have h := congrArg (fun L : LiftTangent [×1]→L[ℝ] LiftTangent => L (fun _ => v))
      (iteratedFDeriv_deck P (A.field t : LiftTangent → LiftTangent) (fun d w => hA d t w) 1 c z)
    simpa only [iteratedFDeriv_one_apply] using h
  simp only [accelerationField,hA,hA₁,hd]

end EulerSmoothCylinderFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual composed acceleration field of the constructed periodic
flow has L² Gevrey jets with its original source amplitudes. -/

noncomputable section

namespace EulerSmoothCylinderFlow

open Set MeasureTheory EulerLiftedGradientSpace EulerCylinderCoverDescent
  EulerSmoothBanachFlow EulerSmoothFlowGevrey
open scoped ContDiff BoundedContinuousFunction

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance

variable (P T : ℝ) [Fact (0 < P)] (hT : 0 ≤ T)
  (A A₁ : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent)
  (hA : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A.field t (z.1,(c : ℝ)+z.2)=A.field t z)
  (hA₁ : ∀ (c : AddSubgroup.zmultiples P) (t : Icc (0 : ℝ) T) z,
    A₁.field t (z.1,(c : ℝ)+z.2)=A₁.field t z)
  (hdiv : ∀ t x,
    LinearMap.trace ℝ LiftTangent (fderiv ℝ (A.field t : LiftTangent → LiftTangent) x).toLinearMap=0)

def materialAccelerationJet (t : Icc (0 : ℝ) T) (q : LiftDomain P) (n : ℕ) :
    LiftTangent [×n]→L[ℝ] LiftTangent :=
  jetSeries P (materialAcceleration T hT A A₁ t) q n

include hA hA₁ in
theorem materialAccelerationJet_local (t : Icc (0 : ℝ) T) (q : LiftDomain P) (n : ℕ) :
    materialAccelerationJet P T hT A A₁ t q n =
      iteratedFDeriv ℝ n (EulerMetricTransport.localFieldLift P
        (descend P (materialAcceleration T hT A A₁ t)) q) 0 := by
  apply jetSeries_eq_local
  exact comp_deck P (accelerationField T A A₁ t)
    (accelerationField_deck P T A A₁ hA hA₁ t) ((flowData T hT A).forward t)
    (EulerCylinderPeriodicFlow.flow_deck P (flowData T hT A) (velocity_deck P T hT A hA) 0 t)

include hA hA₁ hdiv in
theorem materialAccelerationJet_memLp_and_bound (B R C S C₁ S₁ : ℝ)
    (hB : 0 ≤ B) (hR : 0 < R) (hC : 0 ≤ C) (hS : 0 ≤ S)
    (hC₁ : 0 ≤ C₁) (hS₁ : 0 ≤ S₁) (hsmall : B*R*T ≤ 1/8)
    (hb : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2)
    (hLp : ∀ (t : Icc (0 : ℝ) T) j,
      MemLp (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q j) 2 (liftMeasure P))
    (hNorm : ∀ (t : Icc (0 : ℝ) T) j,
      (eLpNorm (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q j)
        2 (liftMeasure P)).toReal ≤ C*S^j*(j.factorial : ℝ)^2)
    (hLp₁ : ∀ (t : Icc (0 : ℝ) T) j,
      MemLp (fun q => jetSeries P (A₁.field t : LiftTangent → LiftTangent) q j) 2 (liftMeasure P))
    (hNorm₁ : ∀ (t : Icc (0 : ℝ) T) j,
      (eLpNorm (fun q => jetSeries P (A₁.field t : LiftTangent → LiftTangent) q j)
        2 (liftMeasure P)).toReal ≤ C₁*S₁^j*(j.factorial : ℝ)^2)
    (n : ℕ) (t : Icc (0 : ℝ) T) :
    MemLp (fun q => materialAccelerationJet P T hT A A₁ t q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q => materialAccelerationJet P T hT A A₁ t q n)
        2 (liftMeasure P)).toReal ≤
          (C₁+3*B*R*C)*(flowRadius B R T (accelerationLpRadius R S S₁))^n*(n.factorial : ℝ)^2 := by
  have hout := accelerationField_memLp_and_bound P T A A₁ B R C S C₁ S₁
    hB hR.le hC hS hC₁ hS₁ hb hLp hNorm hLp₁ hNorm₁
  apply composeJet_memLp_and_bound P T hT A hA hdiv (accelerationField T A A₁ t)
    (accelerationField_contDiff T A A₁ t) (accelerationField_deck P T A A₁ hA hA₁ t)
    B R (C₁+3*B*R*C) (accelerationLpRadius R S S₁)
    hB hR (by positivity) (by unfold accelerationLpRadius; positivity)
    hsmall hb n (fun j _ => (hout j t).1) (fun j _ => (hout j t).2) t

end EulerSmoothCylinderFlow
end
end EulerChunkUnit

section EulerChunkUnit

/-! The actual physical graph flow has smooth square-integrable
displacement, velocity and acceleration, with explicit Gevrey bounds.
Every input estimate is on the original lifted velocity or its genuine
time derivative; no regularity of the output flow is assumed. -/

noncomputable section

namespace EulerPhysicalGraphFlowBounds

open Set MeasureTheory ContinuousLinearMap EulerLiftedGradientSpace EulerCylinderCoverDescent
  EulerSmoothBanachFlow EulerSmoothFlowGevrey EulerGraphInvariantFlow
  EulerLpTranslation EulerLpTranslation.SmoothL2Field EulerPhysicalGraphGevrey
  EulerCylinderGraphGevrey
open scoped ContDiff BoundedContinuousFunction

private local instance (n : ℕ) : NormedAddCommGroup (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance
private local instance (n : ℕ) : NormedSpace ℝ (LiftTangent →ᵇ (LiftTangent [×n]→L[ℝ] LiftTangent)) := inferInstance

structure Data (P T : ℝ) [Fact (0 < P)] where
  time_nonneg : 0 ≤ T
  A : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent
  A₁ : SmoothTimeField (Icc (0 : ℝ) T) LiftTangent LiftTangent
  time_derivative : SmoothTimeField.TimeDerivative T time_nonneg A A₁
  periodic : ∀ (c : AddSubgroup.zmultiples P) t z, A.field t (z.1,(c : ℝ)+z.2)=A.field t z
  periodic_time : ∀ (c : AddSubgroup.zmultiples P) t z, A₁.field t (z.1,(c : ℝ)+z.2)=A₁.field t z
  divergence : ∀ t z,
    LinearMap.trace ℝ LiftTangent (fderiv ℝ (A.field t : LiftTangent → LiftTangent) z).toLinearMap=0
  B : ℝ
  R : ℝ
  C : ℝ
  S : ℝ
  C₁ : ℝ
  S₁ : ℝ
  B_nonneg : 0 ≤ B
  R_pos : 0 < R
  C_nonneg : 0 ≤ C
  S_nonneg : 0 ≤ S
  C₁_nonneg : 0 ≤ C₁
  S₁_nonneg : 0 ≤ S₁
  small : B*R*T ≤ 1/8
  sup_bound : ∀ n, ‖A.jet n‖ ≤ B*R^n*(n.factorial : ℝ)^2
  integrable : ∀ t n,
    MemLp (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q n) 2 (liftMeasure P)
  lp_bound : ∀ t n,
    (eLpNorm (fun q => jetSeries P (A.field t : LiftTangent → LiftTangent) q n) 2 (liftMeasure P)).toReal ≤
      C*S^n*(n.factorial : ℝ)^2
  integrable_time : ∀ t n,
    MemLp (fun q => jetSeries P (A₁.field t : LiftTangent → LiftTangent) q n) 2 (liftMeasure P)
  lp_bound_time : ∀ t n,
    (eLpNorm (fun q => jetSeries P (A₁.field t : LiftTangent → LiftTangent) q n) 2 (liftMeasure P)).toReal ≤
      C₁*S₁^n*(n.factorial : ℝ)^2

namespace Data

variable {P T : ℝ} [Fact (0 < P)] (G : Data P T)

def velocityRadius : ℝ := flowRadius G.B G.R T G.S
def accelerationRadius : ℝ := flowRadius G.B G.R T (4*G.R+G.S+G.S₁)
def accelerationAmplitude : ℝ := G.C₁+3*G.B*G.R*G.C

theorem velocityRadius_nonneg : 0 ≤ G.velocityRadius := by
  have := G.B_nonneg
  have := G.R_pos
  have := G.S_nonneg
  have := G.time_nonneg
  unfold velocityRadius flowRadius
  positivity

theorem accelerationRadius_nonneg : 0 ≤ G.accelerationRadius := by
  have := G.B_nonneg
  have := G.R_pos
  have := G.S_nonneg
  have := G.S₁_nonneg
  have := G.time_nonneg
  unfold accelerationRadius flowRadius
  positivity

theorem accelerationAmplitude_nonneg : 0 ≤ G.accelerationAmplitude := by
  have := G.B_nonneg
  have := G.R_pos
  have := G.C_nonneg
  have := G.C₁_nonneg
  unfold accelerationAmplitude
  positivity

theorem displacement_cylinder_bound (t : Icc (0 : ℝ) T) (n : ℕ) :
    MemLp (fun q => jetSeries P (displacement T G.time_nonneg G.A t) q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q => jetSeries P (displacement T G.time_nonneg G.A t) q n)
        2 (liftMeasure P)).toReal ≤ (T*G.C)*G.velocityRadius^n*(n.factorial : ℝ)^2 := by
  obtain ⟨hi,hn⟩ := EulerSmoothCylinderFlow.displacementJet_memLp_and_bound
    P T G.time_nonneg G.A G.periodic G.divergence G.B G.R G.C G.S
    G.B_nonneg G.R_pos G.C_nonneg G.S_nonneg G.small G.sup_bound n
    (fun s j _ => G.integrable s j) (fun s j _ => G.lp_bound s j) t
  refine ⟨hi,hn.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right t.property.2 G.C_nonneg)
      (pow_nonneg G.velocityRadius_nonneg n)) (sq_nonneg _)

theorem velocity_periodic (t : Icc (0 : ℝ) T) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    materialVelocity T G.time_nonneg G.A t (z.1,(c : ℝ)+z.2)=
      materialVelocity T G.time_nonneg G.A t z :=
  comp_deck P (G.A.field t : LiftTangent → LiftTangent) (fun d y => G.periodic d t y)
    ((flowData T G.time_nonneg G.A).forward t)
    (EulerCylinderPeriodicFlow.flow_deck P (flowData T G.time_nonneg G.A)
      (EulerSmoothCylinderFlow.velocity_deck P T G.time_nonneg G.A G.periodic) 0 t) c z

theorem velocity_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (materialVelocity T G.time_nonneg G.A t) :=
  (G.A.smooth t).comp (forward_contDiff T G.time_nonneg G.A t)

theorem velocity_cylinder_bound (t : Icc (0 : ℝ) T) (n : ℕ) :
    MemLp (fun q => jetSeries P (materialVelocity T G.time_nonneg G.A t) q n) 2 (liftMeasure P) ∧
      (eLpNorm (fun q => jetSeries P (materialVelocity T G.time_nonneg G.A t) q n)
        2 (liftMeasure P)).toReal ≤ G.C*G.velocityRadius^n*(n.factorial : ℝ)^2 :=
  EulerSmoothCylinderFlow.composeJet_memLp_and_bound P T G.time_nonneg G.A G.periodic G.divergence
    (G.A.field t) (G.A.smooth t) (fun c z => G.periodic c t z) G.B G.R G.C G.S
    G.B_nonneg G.R_pos G.C_nonneg G.S_nonneg G.small G.sup_bound n
    (fun j _ => G.integrable t j) (fun j _ => G.lp_bound t j) t

theorem acceleration_periodic (t : Icc (0 : ℝ) T) (c : AddSubgroup.zmultiples P) (z : LiftTangent) :
    materialAcceleration T G.time_nonneg G.A G.A₁ t (z.1,(c : ℝ)+z.2)=
      materialAcceleration T G.time_nonneg G.A G.A₁ t z :=
  comp_deck P (accelerationField T G.A G.A₁ t)
    (EulerSmoothCylinderFlow.accelerationField_deck P T G.A G.A₁ G.periodic G.periodic_time t)
    ((flowData T G.time_nonneg G.A).forward t)
    (EulerCylinderPeriodicFlow.flow_deck P (flowData T G.time_nonneg G.A)
      (EulerSmoothCylinderFlow.velocity_deck P T G.time_nonneg G.A G.periodic) 0 t) c z

theorem acceleration_smooth (t : Icc (0 : ℝ) T) :
    ContDiff ℝ ∞ (materialAcceleration T G.time_nonneg G.A G.A₁ t) :=
  (accelerationField_contDiff T G.A G.A₁ t).comp (forward_contDiff T G.time_nonneg G.A t)

theorem acceleration_cylinder_bound (t : Icc (0 : ℝ) T) (n : ℕ) :
    MemLp (fun q => jetSeries P (materialAcceleration T G.time_nonneg G.A G.A₁ t) q n)
      2 (liftMeasure P) ∧
      (eLpNorm (fun q => jetSeries P (materialAcceleration T G.time_nonneg G.A G.A₁ t) q n)
        2 (liftMeasure P)).toReal ≤ G.accelerationAmplitude*G.accelerationRadius^n*(n.factorial : ℝ)^2 :=
  EulerSmoothCylinderFlow.materialAccelerationJet_memLp_and_bound P T G.time_nonneg G.A G.A₁
    G.periodic G.periodic_time G.divergence G.B G.R G.C G.S G.C₁ G.S₁
    G.B_nonneg G.R_pos G.C_nonneg G.S_nonneg G.C₁_nonneg G.S₁_nonneg
    G.small G.sup_bound G.integrable G.lp_bound G.integrable_time G.lp_bound_time n t

def displacementField (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) :
    SmoothL2Field Vector3 :=
  physicalField P (displacement T G.time_nonneg G.A t)
    (EulerSmoothCylinderFlow.coverDisplacement_deck P T G.time_nonneg G.A G.periodic t)
    (displacement_contDiff T G.time_nonneg G.A t) k m (T*G.C) G.velocityRadius
    (mul_nonneg G.time_nonneg G.C_nonneg) G.velocityRadius_nonneg
    (fun n => (G.displacement_cylinder_bound t n).1) (fun n => (G.displacement_cylinder_bound t n).2)
    ell hell (fst ℝ Vector3 ℝ)

def velocityField (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) :
    SmoothL2Field Vector3 :=
  physicalField P (materialVelocity T G.time_nonneg G.A t) (G.velocity_periodic t) (G.velocity_smooth t)
    k m G.C G.velocityRadius G.C_nonneg G.velocityRadius_nonneg
    (fun n => (G.velocity_cylinder_bound t n).1) (fun n => (G.velocity_cylinder_bound t n).2)
    ell hell (fst ℝ Vector3 ℝ)

def accelerationFieldL2 (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) :
    SmoothL2Field Vector3 :=
  physicalField P (materialAcceleration T G.time_nonneg G.A G.A₁ t)
    (G.acceleration_periodic t) (G.acceleration_smooth t) k m G.accelerationAmplitude G.accelerationRadius
    G.accelerationAmplitude_nonneg G.accelerationRadius_nonneg
    (fun n => (G.acceleration_cylinder_bound t n).1) (fun n => (G.acceleration_cylinder_bound t n).2)
    ell hell (fst ℝ Vector3 ℝ)

theorem displacementField_bound (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T) :
    (G.displacementField k m ell hell t).HasJetBound
      (Real.sqrt (2/P+2*P)*(T*G.C)*(1+G.velocityRadius)) (ell⁻¹*(4*G.velocityRadius*graphFactor k m)) :=
  physicalField_bound P _ _ _ k m (T*G.C) G.velocityRadius
    (mul_nonneg G.time_nonneg G.C_nonneg) G.velocityRadius_nonneg _ _ ell hell hell1
    (fst ℝ Vector3 ℝ) (norm_fst_le ..)

theorem velocityField_bound (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T) :
    (G.velocityField k m ell hell t).HasJetBound
      (Real.sqrt (2/P+2*P)*G.C*(1+G.velocityRadius)) (ell⁻¹*(4*G.velocityRadius*graphFactor k m)) :=
  physicalField_bound P _ _ _ k m G.C G.velocityRadius G.C_nonneg G.velocityRadius_nonneg
    _ _ ell hell hell1 (fst ℝ Vector3 ℝ) (norm_fst_le ..)

theorem accelerationField_bound (k : ℝ) (m : Vector3) (ell : ℝ) (hell : 0 < ell) (hell1 : ell ≤ 1)
    (t : Icc (0 : ℝ) T) :
    (G.accelerationFieldL2 k m ell hell t).HasJetBound
      (Real.sqrt (2/P+2*P)*G.accelerationAmplitude*(1+G.accelerationRadius))
      (ell⁻¹*(4*G.accelerationRadius*graphFactor k m)) :=
  physicalField_bound P _ _ _ k m G.accelerationAmplitude G.accelerationRadius
    G.accelerationAmplitude_nonneg G.accelerationRadius_nonneg _ _ ell hell hell1
    (fst ℝ Vector3 ℝ) (norm_fst_le ..)

variable (k : ℝ) (m : Vector3)
  (hgraph : ∀ t z, graphConstraint k m (G.A.field t z)=0)

include hgraph in
theorem displacementField_eq (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) (x : Vector3) :
    (G.displacementField k m ell hell t).field x =
      displacement T G.time_nonneg (physicalCoefficient k m T G.A ell) t x :=
  (physical_displacement_eq k m T G.time_nonneg G.A hgraph ell hell.ne' t x).symm

include hgraph in
theorem velocityField_eq (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) (x : Vector3) :
    (G.velocityField k m ell hell t).field x =
      materialVelocity T G.time_nonneg (physicalCoefficient k m T G.A ell) t x :=
  (physical_materialVelocity_eq k m T G.time_nonneg G.A hgraph ell hell.ne' t x).symm

include hgraph in
theorem accelerationField_eq (ell : ℝ) (hell : 0 < ell) (t : Icc (0 : ℝ) T) (x : Vector3) :
    (G.accelerationFieldL2 k m ell hell t).field x =
      materialAcceleration T G.time_nonneg (physicalCoefficient k m T G.A ell)
        (physicalCoefficient k m T G.A₁ ell) t x :=
  (physical_materialAcceleration_eq k m T G.time_nonneg G.A G.A₁ hgraph ell hell.ne' t x).symm

end Data
end EulerPhysicalGraphFlowBounds
end
end EulerChunkUnit

section EulerChunkUnit

/-! Uniform bounds on a genuine time derivative turn a continuous family
of paths into a continuous path of bounded fields. -/

noncomputable section

open scoped BoundedContinuousFunction

namespace EulerBoundedPathFamily

open Set EulerVolterraConvolution

variable {X V : Type*} [TopologicalSpace X]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  (T : ℝ) (hT : 0 ≤ T) (f q : X → C(Icc (0 : ℝ) T,V))
  (hf : Continuous f) (C D : ℝ)
  (hC : ∀ t x, ‖f x t‖ ≤ C)
  (hD : 0 ≤ D) (hq : ∀ t x, ‖q x t‖ ≤ D)
  (hd : ∀ x (t : Icc (0 : ℝ) T),
    HasDerivWithinAt (extendPath T hT (f x)) (q x t) (Icc (0 : ℝ) T) t)

def boundedSlice (t : Icc (0 : ℝ) T) : X →ᵇ V :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => f x t)
    ((ContinuousMap.evalCLM ℝ t).continuous.comp hf) C (hC t)

include hq hd in
theorem boundedSlice_lipschitz :
    LipschitzWith ⟨D,hD⟩ (boundedSlice T f hf C hC) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  rw [dist_eq_norm]
  apply (BoundedContinuousFunction.norm_le (mul_nonneg hD dist_nonneg)).2
  intro x
  change ‖f x s - f x t‖ ≤ D * dist s t
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := extendPath T hT (f x)) (f' := extendPath T hT (q x)) (C := D)
    (fun r hr => by simpa only [extendPath, projIcc_of_mem hT hr] using hd x ⟨r,hr⟩)
    (fun r hr => by simpa only [extendPath, projIcc_of_mem hT hr] using hq ⟨r,hr⟩ x)
    (convex_Icc (0 : ℝ) T) t.property s.property
  simpa only [extendPath,
    projIcc_of_mem hT t.property, projIcc_of_mem hT s.property,
    dist_eq_norm, Subtype.dist_eq] using h

def boundedPath : C(Icc (0 : ℝ) T,X →ᵇ V) where
  toFun := boundedSlice T f hf C hC
  continuous_toFun := (boundedSlice_lipschitz T hT f q hf C D hC hD hq hd).continuous

@[simp] theorem boundedPath_apply (t : Icc (0 : ℝ) T) (x : X) :
    boundedPath T hT f q hf C D hC hD hq hd t x = f x t := rfl

theorem boundedPath_norm (hCnonneg : 0 ≤ C) :
    ‖boundedPath T hT f q hf C D hC hD hq hd‖ ≤ C := by
  apply (ContinuousMap.norm_le _ hCnonneg).2
  intro t
  exact (BoundedContinuousFunction.norm_le hCnonneg).2 (hC t)

end EulerBoundedPathFamily
end
end EulerChunkUnit


