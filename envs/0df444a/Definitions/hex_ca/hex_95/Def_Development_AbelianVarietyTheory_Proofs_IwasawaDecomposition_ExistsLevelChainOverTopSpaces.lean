-- Prove2me | Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelChainOverTopSpaces
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelChainOverTopSpaces
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:41:38.193482+00:00
-- url     : https://prove2.me/theorems/ca951726-cc02-5bba-83aa-f5c35b739125
-- title:
--   Exists Level Chain Over Top Spaces
-- statement:
--   Definitions and structural lemmas for Exists Level Chain Over Top Spaces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsLevelChainOverTopSpaces.lean

import Mathlib
import Definitions.hex_16.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RowsRestWordColumnUnitBaseTupleAlt
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_8e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHermPosChainRealEndSpaceTuple
import Definitions.hex_49.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrthonormalBasisAdapted
import Definitions.hex_a6.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHilbertChainOfLevelOverTopsStatement
import Definitions.hex_99.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopSpacesMapOntoChainTopInCoordinatesStatement
import Definitions.hex_fa.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RowFiniteTypePartsSpanAndOrthogonalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar Formalism.IndefR.principalLevelFrame.instCMHostI
open GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
namespace GlobalTheory.Mem.R3.Rw.ChainLevel
end GlobalTheory.Mem.R3.Rw.ChainLevel


