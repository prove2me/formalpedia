-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Sq.altE_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:46:18.239689+00:00
-- url     : https://prove2.me/submissions/c8149715-4f61-47b5-875f-a93526bf8836

import Mathlib
import Definitions.hex_f9.hex_e0.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_SelfDualCovolume
import Definitions.hex_35.hex_e4.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_SplitTripleEquations_MuOneOfSplit

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq Formalism.L2.PairingIndexBounds.Eq.Sq
open Formalism.L2.Th1.H
variable {V : Type} [AddCommGroup V] [Module ℂ V]
namespace Formalism.L2.PairingIndexBounds.Eq.Sq
theorem _root_.solution {H : Sesq V} {Λ : AddSubgroup V} (hsd : IsSelfDual H Λ) {r k : V} (hr : r ∈ Λ) (hk : k ∈ Λ) :
    ∃ m : ℤ, altE H r k = m := by
  have : r ∈ dualLat H Λ := by rw [hsd]; exact hr
  exact this k hk
end Formalism.L2.PairingIndexBounds.Eq.Sq
