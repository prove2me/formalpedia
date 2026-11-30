-- Prove2me | Definitions.hex_fb.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_Patched
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_Patched
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T11:50:29.64922+00:00
-- url     : https://prove2.me/theorems/fba24ac1-259f-46a4-801c-e73ea7436b90
-- title:
--   Patched
-- statement:
--   Definitions and structural lemmas for Patched, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AlgebraTools/Patched.lean

import Mathlib
import Definitions.hex_f3.hex_48.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_UltraDefs
import Definitions.hex_fd.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ULimTrans
import Definitions.hex_d7.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_TowerCompl
import Definitions.hex_4f.hex_66.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegLim
import Definitions.hex_12.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegScal
import Definitions.hex_84.hex_f2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_QRegTower
import Definitions.hex_db.hex_d3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_ULimScal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter UpperTheory.V.AlgebraTools
open scoped TensorProduct
section SlopeTestRemainingChoices
variable {R : Type} [CommRing R] (S : Type) [CommRing S] [Algebra R S]
  {X X' : Type} [AddCommGroup X] [Module R X] [AddCommGroup X'] [Module R X']
end SlopeTestRemainingChoices


