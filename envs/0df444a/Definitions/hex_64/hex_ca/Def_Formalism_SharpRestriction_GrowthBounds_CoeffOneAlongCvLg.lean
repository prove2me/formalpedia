-- Prove2me | Definitions.hex_64.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_CoeffOneAlongCvLg
-- name    : Formalism_SharpRestriction_GrowthBounds_CoeffOneAlongCvLg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T23:14:12.154156+00:00
-- url     : https://prove2.me/theorems/64ca6eb2-d9f2-5fcc-b157-763889ff2ad9
-- title:
--   Coeff One Along Cv Lg
-- statement:
--   Definitions and structural lemmas for Coeff One Along Cv Lg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CoeffOneAlongCvLg.lean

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
variable {C : Type} [Field C]
variable {d : ℕ} {I : Fin 2 → Type} [∀ g, Fintype (I g)] {κ : Type} [Fintype κ]
end SelfConjCharts
end Formalism.L2.FormalSeriesBounds


