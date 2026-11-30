-- Prove2me | Definitions.hex_80.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeInfIsotropicEqSumFractionalIdealSmul
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeInfIsotropicEqSumFractionalIdealSmul
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T03:59:05.580494+00:00
-- url     : https://prove2.me/theorems/80f97f7b-2c27-4da7-ad35-a22707100221
-- title:
--   Lattice Inf Isotropic Eq Sum Fractional Ideal Smul
-- statement:
--   Definitions and structural lemmas for Lattice Inf Isotropic Eq Sum Fractional Ideal Smul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LatticeInfIsotropicEqSumFractionalIdealSmul.lean

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_a8.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Ia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
namespace GlobalTheory.RowLatAssembly
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T : E}
end GlobalTheory.RowLatAssembly


