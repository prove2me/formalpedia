-- Prove2me | Definitions.hex_a9.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilTiedEqOfEqTied
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilTiedEqOfEqTied
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T11:08:20.372059+00:00
-- url     : https://prove2.me/theorems/a93dc442-7e80-5b92-b3ca-31c1476104a9
-- title:
--   Weil Tied Eq Of Eq Tied
-- statement:
--   Definitions and structural lemmas for Weil Tied Eq Of Eq Tied, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/WeilTiedEqOfEqTied.lean

import Mathlib
import Definitions.hex_49.hex_28.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsSplittingCharacterSelf
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_5d.hex_33.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeilEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Th
end GlobalTheory.Mem.Th


