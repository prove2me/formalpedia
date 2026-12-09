-- Prove2me | Definitions.hex_96.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_ValLamOfSubset
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T17:55:28.283457+00:00
-- url     : https://prove2.me/theorems/96df289a-3a12-5041-bfa3-9ebe4c2914e5
-- title:
--   Val Lam Of Subset
-- statement:
--   Definitions and structural lemmas for Val Lam Of Subset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/ValLamOfSubset.lean

import Definitions.hex_2b.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDefs
import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
namespace Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G
section Z
variable {B : Type*} [CommRing B] {σ τ : Type*}
def FinalFormK (k : ℤ) (H : MvPolynomial σ (LaurentPolynomial B)) : Prop := ∀ m, (H.coeff m).coeff k = 0
end Z
section S
variable {R : Type*} [CommRing R] {ι : Type*} {n : ℕ}
end S
end Formalism.MainNotions.Proposition5Numerics


