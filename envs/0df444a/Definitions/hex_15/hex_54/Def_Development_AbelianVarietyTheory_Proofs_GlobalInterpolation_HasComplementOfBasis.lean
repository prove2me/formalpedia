-- Prove2me | Definitions.hex_15.hex_54.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasComplementOfBasis
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:08:34.35845+00:00
-- url     : https://prove2.me/theorems/1554e5ba-7dac-555a-a58a-371564fd48e3
-- title:
--   Has Complement Of Basis
-- statement:
--   Definitions and structural lemmas for Has Complement Of Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasComplementOfBasis.lean

import Mathlib
import Definitions.hex_8a.hex_b9.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_UnitVectorOrthogonal
import Definitions.hex_fa.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnramifiedOfIsCMUnram
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_3b.hex_59.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__LandherrStIffLandherr_9fec213082f17e18
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.BasicNotions.Examples₂ GlobalTheory.IndefiniteRowSideFullHecke.UnitVectorOrthogonal
open scoped Matrix
namespace GlobalTheory.UnitPerp
def negFrom (N p : ℕ) : Fin N → Bool := fun i => decide (p ≤ (i : ℕ))
section Generic
variable {E : Type} [Field E] [NumberField E] [StarRing E]
end Generic
section CM
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.SelfDualGenus GlobalTheory.LocalConjugacy
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
end CM
end GlobalTheory.UnitPerp
end


