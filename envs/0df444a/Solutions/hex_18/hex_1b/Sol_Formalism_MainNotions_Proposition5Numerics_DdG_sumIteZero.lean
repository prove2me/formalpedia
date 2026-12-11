-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.DdG.sumIteZero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T16:53:45.099767+00:00
-- url     : https://prove2.me/submissions/bb95c30d-6163-4c46-9925-3b316fbe2e6e

import Definitions.hex_c3.hex_07.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_RestValBdG
import Definitions.hex_70.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDd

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
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.Proposition5Numerics.DdG
namespace Formalism.MainNotions.Proposition5Numerics.DdG
theorem _root_.solution {α β : Type} [Fintype α] (g : α → β) (h : α → ℕ) (b : β)
    (hu : ∀ t, g t ≠ b) : (∑ t, if g t = b then h t else 0) = 0 := Finset.sum_eq_zero fun t _ => if_neg (hu t)
end Formalism.MainNotions.Proposition5Numerics.DdG
