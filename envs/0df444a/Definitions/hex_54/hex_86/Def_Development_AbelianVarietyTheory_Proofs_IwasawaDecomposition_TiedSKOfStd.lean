-- Prove2me | Definitions.hex_54.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TiedSKOfStd
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TiedSKOfStd
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T08:17:58.576398+00:00
-- url     : https://prove2.me/theorems/5486191c-709f-5aea-905e-f7ec01e6a191
-- title:
--   Tied SKOf Std
-- statement:
--   Definitions and structural lemmas for Tied SKOf Std, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TiedSKOfStd.lean

import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_61.hex_14.Def_Formalism_LocalToGlobal_ClassSK
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.Col2.TC.KerSK
end GlobalTheory.Mem.Col2.TC.KerSK


