-- Prove2me | Definitions.hex_83.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosCombinationSmoothConeSymmIntForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPosCombinationSmoothConeSymmIntForm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T11:18:53.919619+00:00
-- url     : https://prove2.me/theorems/838c467d-4f6a-596b-aec3-4c1650c37ac8
-- title:
--   Exists Pos Combination Smooth Cone Symm Int Form
-- statement:
--   Definitions and structural lemmas for Exists Pos Combination Smooth Cone Symm Int Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPosCombinationSmoothConeSymmIntForm.lean

import Mathlib
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.Poinc
namespace GlobalTheory.ConeInterior
section Help
variable {O : Type} [CommRing O] {bar : O → O} {φ : InvFun O} {X : Type} [AddCommGroup X] [Module O X]
  [Module.Finite O X]
end Help
end GlobalTheory.ConeInterior


