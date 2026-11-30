-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.StandardMonomialSpace.comb_deg_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:22:15.267138+00:00
-- url     : https://prove2.me/submissions/b4422237-a990-4fa9-9c2a-660c3643b141

import Definitions.hex_32.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeRename
import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_ef.hex_5e.Def_Formalism_SharpRestriction_GrowthBounds_ValuationLowestDegreeMapFractionField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints Formalism.MainNotions.G.Joints.StandardMonomialSpace
open Formalism.MainNotions.G
open Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.CovariantDegrees
namespace Formalism.MainNotions.G.Joints.StandardMonomialSpace
theorem _root_.solution {n N : ℕ} {LL : Letters (Fin N)} {b c : Fin N → ℕ} (P : PPath n N LL b)
    (P' : PPath n N LL c) (h : P.mu = P'.mu) : b = c := by
  funext i
  have h1 := P.step i
  have h2 := P'.step i
  rw [← h] at h2
  by_cases hv : LL.vec i = true
  · rw [if_pos hv] at h1 h2
    have := h1.2.2.symm.trans h2.2.2
    exact_mod_cast this
  · rw [if_neg hv] at h1 h2
    have := h1.2.2.symm.trans h2.2.2
    exact_mod_cast this
end Formalism.MainNotions.G.Joints.StandardMonomialSpace
