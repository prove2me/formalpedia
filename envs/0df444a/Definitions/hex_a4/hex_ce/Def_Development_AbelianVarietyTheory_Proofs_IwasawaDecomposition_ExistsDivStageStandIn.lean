-- Prove2me | Definitions.hex_a4.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDivStageStandIn
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDivStageStandIn
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T06:59:11.249483+00:00
-- url     : https://prove2.me/theorems/a4ce4aa1-fd18-5d27-8ada-28a0ad9e9eca
-- title:
--   Exists Div Stage Stand In
-- statement:
--   Definitions and structural lemmas for Exists Div Stage Stand In, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDivStageStandIn.lean

import Mathlib
import Definitions.hex_69.hex_87.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SameForm
import Definitions.hex_a1.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearIndependentSemilinearOfBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Df
attribute [local instance] GlobalTheory.Mem.Col2.starE
namespace GlobalTheory.Mem.Df
end GlobalTheory.Mem.Df


