-- Prove2me | solution 1 for GlobalTheory.Mem.WeilExists.weilEx_of_weilRepresentation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:19:12.965067+00:00
-- url     : https://prove2.me/submissions/babfe49d-bffd-490d-b5f0-05a5dcf431a5

import Mathlib
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_90.hex_32.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsWeilOnOfCoord
import Definitions.hex_2c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepresentationRulesHoldStatement
import Definitions.hex_1e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicWeilRepresentationWithRulesExists
import Theorems.hex_3b.hex_6c.Thm_GlobalTheory_Mem_Th_weilEx_of
import Theorems.hex_13.hex_37.Thm_GlobalTheory_Mem_WeilTransport_weilCoreEx_of_datum
import Theorems.hex_1e.hex_88.Thm_GlobalTheory_T_weilRepresentationRules_hold


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.WeilExists
namespace GlobalTheory.Mem.WeilExists
theorem _root_.solution : GlobalTheory.Published.WeilRepresentationUnitaryPair → ∀ D : D7, WeilEx D := fun h D =>
  weilEx_of
    (GlobalTheory.Mem.WeilTransport.weilCoreEx_of_datum D fun ψ hψ S T χS χT h1 h2 h3 h4 => h D ψ S T χS χT hψ h1 h2 h3 h4)
    (GlobalTheory.T.weilRepresentationRules_hold D)
end GlobalTheory.Mem.WeilExists
