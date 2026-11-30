-- Prove2me | Definitions.hex_63.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DigitsOKOfCompat
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_DigitsOKOfCompat
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:22:04.050431+00:00
-- url     : https://prove2.me/theorems/6308c8dd-b6ea-5d2d-9ae1-b12b8d966656
-- title:
--   Digits OKOf Compat
-- statement:
--   Definitions and structural lemmas for Digits OKOf Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/DigitsOKOfCompat.lean

import Definitions.hex_c0.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CoarseCLower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
section Chain
variable {s : ℕ} {p r : ℕ} (S : SegData s) (aTop : Fin s → ℕ) (b : SegBlock s r)
end Chain
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
end Formalism.MainNotions.G.SymmetricFormBlocks
end


