-- Prove2me | Definitions.hex_66.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SerEqZmOfParity
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SerEqZmOfParity
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T17:12:33.776724+00:00
-- url     : https://prove2.me/theorems/66111343-70a3-5cfc-b13d-77a847c5acf3
-- title:
--   Ser Eq Zm Of Parity
-- statement:
--   Definitions and structural lemmas for Ser Eq Zm Of Parity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/FrobeniusHodgeTateLaws/SerEqZmOfParity.lean

import Definitions.hex_17.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_FrobeniusHodgeTateLaws_SerVal
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.EisM GlobalTheory.KummerEisensteinGalois
namespace UpperTheory.V.Z.Kato.Joint
def twb (N : ℕ) (s : ℂ) (b : ℤ) : ℤ → ℂ := fun B =>
  (if (B : ZMod N) = b then 1 else 0) - s * (if (B : ZMod N) = -b then 1 else 0)
def hz {N : ℕ} [NeZero N] (θ : DirichletCharacter ℂ N) (z : ZMod N) : ℂ :=
  ∑ y : ZMod N, θ y * ZMod.stdAddChar (y * z)
end UpperTheory.V.Z.Kato.Joint
end


