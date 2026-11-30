-- Prove2me | Definitions.hex_ab.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_EpsMemLatSIff
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T21:12:29.823537+00:00
-- url     : https://prove2.me/theorems/ab1c687c-b8c6-5a53-ab3c-3958a4eda6de
-- title:
--   Eps Mem Lat SIff
-- statement:
--   Definitions and structural lemmas for Eps Mem Lat SIff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EpsMemLatSIff.lean

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P
open scoped TensorProduct Matrix
namespace GlobalTheory.GenusCong
open GlobalTheory.NormSum.RepAt
section Ad
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
end Ad
end GlobalTheory.GenusCong


