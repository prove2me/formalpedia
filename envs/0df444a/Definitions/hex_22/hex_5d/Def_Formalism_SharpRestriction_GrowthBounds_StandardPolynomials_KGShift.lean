-- Prove2me | Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
-- name    : Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:45:28.093404+00:00
-- url     : https://prove2.me/theorems/225da1cc-fd2b-588b-b695-123098524cb9
-- title:
--   KGShift
-- statement:
--   Definitions and structural lemmas for KGShift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/KGShift.lean

import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
section Hom
variable {σ R : Type} [CommRing R]
def HomG (φ : (σ →₀ ℕ) →+ ℕ) (d : ℕ) (P : MvPolynomial σ R) : Prop := ∀ m ∈ P.support, φ m = d
end Hom
section Shift
variable {n : ℕ} {P : Type} [CommRing P]
end Shift
end Formalism.MainNotions.ColumnSystems.Pf.Col


