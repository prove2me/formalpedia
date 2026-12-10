-- Prove2me | Definitions.hex_26.hex_d6.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickLem
-- name    : Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickLem
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-10T08:16:50.719411+00:00
-- url     : https://prove2.me/theorems/26d652ff-4840-5f2e-b926-fbffa67e7e22
-- title:
--   Pick Lem
-- statement:
--   Definitions and structural lemmas for Pick Lem, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DiagonalSupport/PickLem.lean

import Definitions.hex_18.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_PickDefs
import Definitions.hex_ae.hex_21.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_Proposition5OfThreeParts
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
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.G.GLWeightTheory
section Co
variable {σ τ : Type} {Kf : Type} [Field Kf]
end Co
section VB
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {σ : Type}
end VB
end Formalism.MainNotions.Proposition5Numerics


