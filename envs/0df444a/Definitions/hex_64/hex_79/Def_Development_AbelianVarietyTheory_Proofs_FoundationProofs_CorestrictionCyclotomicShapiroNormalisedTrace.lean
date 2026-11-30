-- Prove2me | Definitions.hex_64.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_CorestrictionCyclotomicShapiroNormalisedTrace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T17:27:55.390353+00:00
-- url     : https://prove2.me/theorems/64798a2d-fc5f-51c0-82ca-106ad5185bfd
-- title:
--   Corestriction Cyclotomic Shapiro Normalised Trace
-- statement:
--   Definitions and structural lemmas for Corestriction Cyclotomic Shapiro Normalised Trace, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/CorestrictionCyclotomicShapiroNormalisedTrace.lean

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_c8.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsOfEmbedding
import Definitions.hex_56.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexStabilizer
import Definitions.hex_8e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueNormalizedCyclotomicTrace
import Definitions.hex_24.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubOneMulSumEq
import Definitions.hex_d8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PowPrimeStep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
namespace GlobalTheory.Glue.CorShap
section Cg
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {l n : ℕ}
end Cg
section Lev
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
end Lev
section Tt
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω]
def Tt (ε : Ω →+* ℂ) (p L n : ℕ) (g : Ω ≃ₐ[ℚ] Ω) (t : ZMod (p ^ n)) : Prop :=
  g (zt ε p (L + n)) = zt ε p n ^ t.val * zt ε p (L + n)
variable {ε : Ω →+* ℂ} {p : ℕ} [Fact p.Prime] {L n : ℕ}
end Tt
section Alg
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {A : ValuationSubring Ω} {l n : ℕ}
end Alg
section Inert
open ReciprocityTheory.Gal Pointwise
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω]
end Inert
end GlobalTheory.Glue.CorShap


