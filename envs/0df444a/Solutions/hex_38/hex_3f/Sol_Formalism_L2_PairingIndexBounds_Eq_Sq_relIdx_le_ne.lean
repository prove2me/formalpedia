-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Eq.Sq.relIdx_le_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T18:32:03.562874+00:00
-- url     : https://prove2.me/submissions/4f10ba40-af49-48c4-8803-93fe7b494835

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
theorem _root_.solution {Λ Λ' P : AddSubgroup V} (h : relIdx Λ Λ' ≠ 0) (hle : P ≤ Λ') : relIdx Λ P ≠ 0 := by
  unfold relIdx at *
  have : Λ.IsFiniteRelIndex Λ' := AddSubgroup.isFiniteRelIndex_iff_relIndex_ne_zero.2 h
  have : Λ.IsFiniteRelIndex P := AddSubgroup.isFiniteRelIndex_of_le_right Λ hle
  exact AddSubgroup.relIndex_ne_zero
end Formalism.L2.PairingIndexBounds.Eq.Sq
