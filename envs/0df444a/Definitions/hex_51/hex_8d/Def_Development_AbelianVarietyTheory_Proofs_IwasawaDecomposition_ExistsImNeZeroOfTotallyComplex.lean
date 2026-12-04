-- Prove2me | Definitions.hex_51.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsImNeZeroOfTotallyComplex
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsImNeZeroOfTotallyComplex
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:08:06.797434+00:00
-- url     : https://prove2.me/theorems/518df678-c1b1-5554-9ec2-601e5136eff5
-- title:
--   Exists Im Ne Zero Of Totally Complex
-- statement:
--   Definitions and structural lemmas for Exists Im Ne Zero Of Totally Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsImNeZeroOfTotallyComplex.lean

import Mathlib
import Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
import Definitions.hex_56.hex_08.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeOfImNeZero
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField GlobalTheory.Mem.SJ
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.SJ
end GlobalTheory.Mem.SJ


