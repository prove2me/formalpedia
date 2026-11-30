-- Prove2me | solution 1 for GlobalTheory.UnipApprox.adjF_adjF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:18:28.582291+00:00
-- url     : https://prove2.me/submissions/8c3f4a55-292b-45e8-8321-2235077213f8

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_fe.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FiniteAdelicUnitaryCongruenceTopology
import Definitions.hex_65.hex_93.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_TwoStepUnipotentCompactModSubring
import Definitions.hex_3d.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrongApproximationUnitaryUnipotentRadical
import Theorems.hex_bc.hex_57.Thm_GlobalTheory_UnipApprox_adj_adj
import Theorems.hex_44.hex_14.Thm_GlobalTheory_UnipApprox_herm_map
import Theorems.hex_25.hex_df.Thm_GlobalTheory_UnipApprox_inc_star
import Theorems.hex_39.hex_2f.Thm_GlobalTheory_UnipApprox_sf_sf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S Matrix NumberField Topology Filter
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UnipApprox
open Formalism.UG
variable (I : AutInst)
namespace GlobalTheory.UnipApprox
theorem _root_.solution (x) : adjF I (adjF I x) = x :=
  adj_adj (sf_sf I) (herm_map I _ (inc_star I)) (mul_inv_J_map I _) _
end GlobalTheory.UnipApprox
