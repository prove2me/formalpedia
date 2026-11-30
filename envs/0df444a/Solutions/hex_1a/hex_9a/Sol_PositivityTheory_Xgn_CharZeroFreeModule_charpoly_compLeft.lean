-- Prove2me | solution 1 for PositivityTheory.Xgn.CharZeroFreeModule.charpoly_compLeft
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:01:41.62267+00:00
-- url     : https://prove2.me/submissions/22ab710b-1cb5-4d7e-939f-f365e0f6ba64

import Mathlib
import Definitions.hex_30.hex_34.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharZeroFreeModule

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.CharZeroFreeModule
open Polynomial
namespace PositivityTheory.Xgn.CharZeroFreeModule
theorem _root_.solution {k V : Type} [Field k] [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (f : Module.End k V) (r : ℕ) :
    LinearMap.charpoly (f.compLeft (Fin r)) = f.charpoly ^ r := by
  induction r with
  | zero =>
    rw [pow_zero, ← (LinearMap.charpoly_monic _).natDegree_eq_zero, LinearMap.charpoly_natDegree]
    exact Module.finrank_zero_of_subsingleton
  | succ r ih =>
    rw [pow_succ', ← ih, ← LinearMap.charpoly_prodMap,
      ← LinearEquiv.charpoly_conj (Fin.consLinearEquiv k (fun _ : Fin (r + 1) => V))]
    congr 1
    refine LinearMap.ext fun v => funext fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [LinearEquiv.conj_apply]
    · simp [LinearEquiv.conj_apply, Fin.tail]
end PositivityTheory.Xgn.CharZeroFreeModule
