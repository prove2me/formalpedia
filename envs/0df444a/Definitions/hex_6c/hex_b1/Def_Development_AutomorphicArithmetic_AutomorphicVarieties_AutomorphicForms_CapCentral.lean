-- Prove2me | Definitions.hex_6c.hex_b1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_CapCentral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T14:59:42.340179+00:00
-- url     : https://prove2.me/theorems/6cb1b27d-52bc-50b8-a011-b92bf003acb8
-- title:
--   Cap Central
-- statement:
--   Definitions and structural lemmas for Cap Central, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/CapCentral.lean

import Mathlib
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Definitions.hex_5d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CapCommuteRtInfGL
import Definitions.hex_a2.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasInfCharInfCharOfCommute
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host
open GlobalTheory.CuspRep (Af GA finGL)
namespace UpperTheory.V.TR.Cen
variable {E : Type} [Field E] [NumberField E] [IsTotallyReal E] {a : ℕ}
end UpperTheory.V.TR.Cen


