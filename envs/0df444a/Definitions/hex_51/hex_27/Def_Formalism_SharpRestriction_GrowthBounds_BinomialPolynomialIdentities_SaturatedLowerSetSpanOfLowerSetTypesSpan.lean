-- Prove2me | Definitions.hex_51.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
-- name    : Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_SaturatedLowerSetSpanOfLowerSetTypesSpan
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T22:53:54.647957+00:00
-- url     : https://prove2.me/theorems/5127568d-cd5f-5fe7-b505-9a61711aa9c8
-- title:
--   Saturated Lower Set Span Of Lower Set Types Span
-- statement:
--   Definitions and structural lemmas for Saturated Lower Set Span Of Lower Set Types Span, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialPolynomialIdentities/SaturatedLowerSetSpanOfLowerSetTypesSpan.lean

import Definitions.hex_78.hex_f7.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_FormalSeriesConditionsB1ToB4
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open scoped Pointwise
namespace Formalism.MainNotions.G.ColumnFamilies
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.G.GLWeightTheory Formalism.MainNotions.G.Joints
section
variable {O : Type} [CommRing O] {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
def wd (R : Type) [CommRing R] (x : WI n N LL B) : MvPolynomial (Fin N × Fin n) R := Psi R x.1.1.mu x.1.2
end
end Formalism.MainNotions.G.ColumnFamilies


