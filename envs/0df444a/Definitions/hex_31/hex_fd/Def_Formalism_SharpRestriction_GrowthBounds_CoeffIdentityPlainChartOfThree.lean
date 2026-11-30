-- Prove2me | Definitions.hex_31.hex_fd.Def_Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
-- name    : Formalism_SharpRestriction_GrowthBounds_CoeffIdentityPlainChartOfThree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:15:36.699707+00:00
-- url     : https://prove2.me/theorems/31fd0916-445e-589a-b004-1ca5c46fdc96
-- title:
--   Coeff Identity Plain Chart Of Three
-- statement:
--   Definitions and structural lemmas for Coeff Identity Plain Chart Of Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffIdentityPlainChartOfThree.lean

import Definitions.hex_5e.hex_38.Def_Formalism_SharpRestriction_GrowthBounds_MixedCoefficientClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
namespace Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds
namespace SelfConjCharts
open MaximalIdealCongruence
variable {C : Type} [Field C] {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
end SelfConjCharts
section Self
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {I0 : Type} [Fintype I0]
end Self
end Formalism.L2.FormalSeriesBounds


