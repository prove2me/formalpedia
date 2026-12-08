-- Prove2me | solution 1 for GlobalTheory.HeisTarget.heisenbergTarget
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T05:41:48.394045+00:00
-- url     : https://prove2.me/submissions/25b19949-96fb-46b3-9cac-7cd6e988149e

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_aa.hex_01.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ThetaAbsoluteSum
import Definitions.hex_e4.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_TransvectionAction
import Definitions.hex_25.hex_92.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_WeilDatumExistence
import Definitions.hex_0b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergOperatorThetaFunctionalMixedSourceModeStatement
import Definitions.hex_76.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittMixedCoordsConjHermitianAdjointStatement
import Definitions.hex_da.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HermitianAdjointSymplecticActionThetaHeisenbergStatement
import Definitions.hex_b8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModel
import Theorems.hex_fe.hex_d4.Thm_GlobalTheory_HeisTarget_mixT_heis_incX
import Theorems.hex_24.hex_75.Thm_GlobalTheory_HeisTarget_mixedModelTarget_heisenberg_anisotropic_part
import Theorems.hex_45.hex_da.Thm_GlobalTheory_HeisTarget_hasSum_mixT
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_8b.hex_26.Thm_GlobalTheory_MixModel_Check_mixT_heis_incX
import Theorems.hex_b4.hex_6f.Thm_GlobalTheory_MixModel_Check_mixedModelTarget_heisenberg_anisotropic_part
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Unf
noncomputable section
open GlobalTheory GlobalTheory.HeisTarget
variable {D : D7}
namespace GlobalTheory.HeisTarget
theorem _root_.solution (D : D7) : GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule.HeisenbergTarget D := by
  intro ψ hψ S T T₀ ρ d μ 𝓕 hμ f hf
  exact ⟨fun ξ y => mixT_heis_incX d hμ hf ξ y, fun w₀ y => mixedModelTarget_heisenberg_anisotropic_part d f w₀ y, hasSum_mixT hψ d hμ hf⟩
end GlobalTheory.HeisTarget
