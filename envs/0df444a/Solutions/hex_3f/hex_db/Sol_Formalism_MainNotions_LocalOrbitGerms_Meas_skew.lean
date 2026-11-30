-- Prove2me | solution 1 for Formalism.MainNotions.LocalOrbitGerms.Meas.skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:47:50.373084+00:00
-- url     : https://prove2.me/submissions/389c1812-91fe-4f05-bb65-bb4437967de9

import Definitions.hex_b9.hex_4e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GermExpansionMatrixFunction
import Definitions.hex_14.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EqZeroOfIdealCompact
import Definitions.hex_b4.hex_3e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_KernelQuotientFinite
import Definitions.hex_8b.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AddedBlockKernelSupport
import Definitions.hex_5f.hex_47.Def_Formalism_DoubleCosetMeasures_LatticeCoset
import Definitions.hex_f8.hex_ea.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_IsIntOfLatOfLe
import Definitions.hex_4f.hex_0f.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_MulInvBlockDiagApplySameBlock
import Definitions.hex_e6.hex_91.Def_Formalism_DoubleCosetMeasures_LowerUnipotentOrbits_ExistsContinuousLowerUpperEntry
import Definitions.hex_28.hex_18.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalModelPeriodLattices
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_a8.hex_67.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_add
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_8a.hex_08.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_MemM_add
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open Formalism Formalism.MainNotions Formalism.MainNotions.LocalOrbitGerms
open Formalism.MainNotions.LocalOrbitGerms.Meas
variable {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [AddCommGroup E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [SigmaFinite μ] [μ.IsAddLeftInvariant]
namespace Formalism.MainNotions.LocalOrbitGerms.Meas
theorem _root_.solution (S : ι → Prop) [DecidablePred S] (g : (ι → E) → ι → E) (hg : Measurable g)
    (hdep : ∀ x x', (∀ j, ¬ S j → x j = x' j) → g x = g x') (hsupp : ∀ x i, ¬ S i → g x i = 0) :
    MeasurePreserving (skewEquiv S g hg hdep hsupp) (Measure.pi fun _ => μ)
      (Measure.pi fun _ => μ) := by
  let Φ := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι => E) S
  have hΦ : MeasurePreserving Φ (Measure.pi fun _ => μ)
      ((Measure.pi fun _ : Subtype S => μ).prod (Measure.pi fun _ : {i // ¬ S i} => μ)) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ => μ) S
  have hz : Measurable (fun v : {i // ¬ S i} → E => ((0 : Subtype S → E), v)) := by
    first
      | exact measurable_const.prodMk measurable_id
      | exact measurable_const.prod_mk measurable_id
      | exact Measurable.prod measurable_const measurable_id
  let G : ({i // ¬ S i} → E) → (Subtype S → E) := fun v i => g (Φ.symm (0, v)) i.1
  have hGm : Measurable G := by
    refine measurable_pi_iff.2 fun i => ?_
    exact (measurable_pi_apply i.1).comp (hg.comp (Φ.symm.measurable.comp hz))
  have hF : MeasurePreserving (fun p : ({i // ¬ S i} → E) × (Subtype S → E) => (id p.1, G p.1 + p.2))
      ((Measure.pi fun _ : {i // ¬ S i} => μ).prod (Measure.pi fun _ : Subtype S => μ))
      ((Measure.pi fun _ : {i // ¬ S i} => μ).prod (Measure.pi fun _ : Subtype S => μ)) := by
    refine MeasurePreserving.skew_product (g := fun v u => G v + u) (MeasurePreserving.id _) ?_ ?_
    · exact (hGm.comp measurable_fst).add measurable_snd
    · first
        | exact Filter.Eventually.of_forall fun v => map_add_left_eq_self _ (G v)
        | exact Filter.eventually_of_forall fun v => map_add_left_eq_self _ (G v)
  have hsw1 : MeasurePreserving (Prod.swap : (Subtype S → E) × ({i // ¬ S i} → E) → _)
      ((Measure.pi fun _ : Subtype S => μ).prod (Measure.pi fun _ : {i // ¬ S i} => μ))
      ((Measure.pi fun _ : {i // ¬ S i} => μ).prod (Measure.pi fun _ : Subtype S => μ)) :=
    Measure.measurePreserving_swap
  have hsw2 : MeasurePreserving (Prod.swap : ({i // ¬ S i} → E) × (Subtype S → E) → _)
      ((Measure.pi fun _ : {i // ¬ S i} => μ).prod (Measure.pi fun _ : Subtype S => μ))
      ((Measure.pi fun _ : Subtype S => μ).prod (Measure.pi fun _ : {i // ¬ S i} => μ)) :=
    Measure.measurePreserving_swap
  have hall := (MeasurePreserving.symm Φ hΦ).comp (hsw2.comp (hF.comp (hsw1.comp hΦ)))
  convert hall using 1
  funext x
  funext i
  show x i + g x i = (if h : S i then (G (fun j : {i // ¬ S i} => x j) + fun j : Subtype S => x j) ⟨i, h⟩
    else (fun j : {i // ¬ S i} => x j) ⟨i, h⟩)
  by_cases h : S i
  · rw [dif_pos h]
    have hx : g (Φ.symm (0, fun j : {i // ¬ S i} => x j)) = g x := by
      apply hdep
      intro j hj
      show (if h' : S j then (0 : Subtype S → E) ⟨j, h'⟩ else (fun j : {i // ¬ S i} => x j) ⟨j, h'⟩) = x j
      rw [dif_neg hj]
    show x i + g x i = g (Φ.symm (0, fun j : {i // ¬ S i} => x j)) i + x i
    rw [hx, add_comm]
  · rw [dif_neg h, hsupp x i h, add_zero]
end Formalism.MainNotions.LocalOrbitGerms.Meas
