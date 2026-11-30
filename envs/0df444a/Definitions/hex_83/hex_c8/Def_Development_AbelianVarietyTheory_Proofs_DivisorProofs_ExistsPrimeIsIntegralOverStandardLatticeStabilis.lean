-- Prove2me | Definitions.hex_83.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeIsIntegralOverStandardLatticeStabilis
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPrimeIsIntegralOverStandardLatticeStabilis
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:24:04.212818+00:00
-- url     : https://prove2.me/theorems/83c83c63-0ac3-4570-b927-4d538cfe6d38
-- title:
--   Exists Prime Is Integral Over Standard Lattice Stabilis
-- statement:
--   Definitions and structural lemmas for Exists Prime Is Integral Over Standard Lattice Stabilis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPrimeIsIntegralOverStandardLatticeStabilis.lean

import Mathlib
import Definitions.hex_aa.hex_37.Def_Development_AbelianVarietyTheory_Statements_CuspidalUnitaryTwists_ExistsSmallSpherical
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped TensorProduct
namespace GlobalTheory.NormSum.IntOver
section Ad
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
end Ad
end GlobalTheory.NormSum.IntOver


