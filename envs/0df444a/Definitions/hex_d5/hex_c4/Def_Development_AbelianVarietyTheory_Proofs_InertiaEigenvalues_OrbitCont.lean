-- Prove2me | Definitions.hex_d5.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrbitCont
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrbitCont
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T23:43:55.202098+00:00
-- url     : https://prove2.me/theorems/d5c47833-b7eb-5943-92dc-96cd2774a5f5
-- title:
--   Orbit Cont
-- statement:
--   Definitions and structural lemmas for Orbit Cont, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OrbitCont.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Pst
namespace GlobalTheory.LTChar
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.LTChar


