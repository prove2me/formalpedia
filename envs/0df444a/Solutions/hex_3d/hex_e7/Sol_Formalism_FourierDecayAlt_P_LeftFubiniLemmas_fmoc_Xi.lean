-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.fmoc_Xi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T18:15:26.518458+00:00
-- url     : https://prove2.me/submissions/58e0861f-f601-426a-9988-c40ff40e7fcd

import Definitions.hex_9b.hex_55.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GaXiSplit
import Definitions.hex_09.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_JfBetaAdjCOfLemmaBNorm
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_83.hex_f1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhiBoundPartsOfRadicalParametrisation
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_bf.hex_33.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContDiffBumpG
import Theorems.hex_df.hex_cb.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_fmoc_RC
import Theorems.hex_d7.hex_3a.Thm_Formalism_FourierDecayAlt_P_AdicNeighbourhood_Near_prod
import Theorems.hex_27.hex_96.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_sf_RC
import Theorems.hex_89.hex_4b.Thm_Formalism_FourierDecayAlt_P_InverseBoundedFixedPoint_LW_prod
import Theorems.hex_29.hex_cc.Thm_Formalism_FourierDecayAlt_P_MAx1_WeylSymmetry_Ent_prod
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_9a.hex_ff.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Bd_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (σ : Equiv.Perm (Fin p)) : MeasureTheory.IsFiniteMeasureOnCompacts (U.muXi k p 0 ρ σ) := by
  have h1 : IsFiniteMeasureOnCompacts (U.muRC k p ρ) := fmoc_RC
  have h1' : SigmaFinite (U.muRC k p ρ) := Formalism.FourierDecayAlt.P.Dx2.SplitF.sf_RC p ρ
  have h2 : IsFiniteMeasureOnCompacts ((U.muRC k p ρ).prod (U.muRC k p ρ)) :=
    Measure.prod.instIsFiniteMeasureOnCompacts _ _
  have a1 : IsFiniteMeasureOnCompacts (volume : Measure (Fin 0 → Fin p → ℂ)) := inferInstance
  have a2 : IsFiniteMeasureOnCompacts (volume : Measure (Fin p → Fin 0 → ℂ)) := inferInstance
  have a2' : SigmaFinite (volume : Measure (Fin p → Fin 0 → ℂ)) := inferInstance
  have a3 : IsFiniteMeasureOnCompacts (volume : Measure (U.LW σ → ℂ)) := inferInstance
  have a4 : IsFiniteMeasureOnCompacts (volume : Measure (G.UT p → ℂ)) := inferInstance
  have a4' : SigmaFinite (volume : Measure (G.UT p → ℂ)) := inferInstance
  have b1 : IsFiniteMeasureOnCompacts (volume : Measure ((Fin 0 → Fin p → ℂ) × (Fin p → Fin 0 → ℂ))) := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsFiniteMeasureOnCompacts _ _
  have b2 : IsFiniteMeasureOnCompacts (volume : Measure ((U.LW σ → ℂ) × (G.UT p → ℂ))) := by
    rw [Measure.volume_eq_prod]; exact Measure.prod.instIsFiniteMeasureOnCompacts _ _
  have b2' : SigmaFinite (volume : Measure ((U.LW σ → ℂ) × (G.UT p → ℂ))) := by
    rw [Measure.volume_eq_prod]; infer_instance
  have b3 : IsFiniteMeasureOnCompacts (U.muXiH p 0 σ) := by
    unfold U.muXiH; rw [Measure.volume_eq_prod]; exact Measure.prod.instIsFiniteMeasureOnCompacts _ _
  have b3' : SigmaFinite (U.muXiH p 0 σ) := by
    unfold U.muXiH; rw [Measure.volume_eq_prod]; infer_instance
  unfold U.muXi
  exact Measure.prod.instIsFiniteMeasureOnCompacts _ _
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
