-- Prove2me | Definitions.hex_03.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassEqKummerCharacterOfChosenRootFunctionFi
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassEqKummerCharacterOfChosenRootFunctionFi
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T15:23:59.180483+00:00
-- url     : https://prove2.me/theorems/036fc108-cff5-542b-b2e6-c9c5f969b604
-- title:
--   Edge Class Eq Kummer Character Of Chosen Root Function Fi
-- statement:
--   Definitions and structural lemmas for Edge Class Eq Kummer Character Of Chosen Root Function Fi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EdgeClassEqKummerCharacterOfChosenRootFunctionFi.lean

import Mathlib
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_13.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeCupProps
import Definitions.hex_48.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerGeneratorOfChar
import Definitions.hex_4f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitMulPowOfKummerVanishesOnInertiaCurve
import Definitions.hex_46.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeEqZeroOfInert
import Definitions.hex_2e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerExponentOfGaloisElementIsKummerCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K4 GlobalTheory.KEdge GlobalTheory.NeedB Polynomial
namespace GlobalTheory.K4.TopSpec
variable {F K Ω : Type} [Field F] [Field K] [Field Ω] [Algebra F K] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
end GlobalTheory.K4.TopSpec


