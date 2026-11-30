-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.PB.shiftEquiv_symm_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T17:50:38.344934+00:00
-- url     : https://prove2.me/submissions/c184857e-fc77-4f73-ab6d-272a55f39263

import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Definitions.hex_7b.hex_94.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ConstantCoeffSubstAlgHom
import Theorems.hex_71.hex_20.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_PB_shiftEquiv_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.PB
open PowerSeries
variable {O : Type*} [CommRing O] [IsLocalRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable (t : O) (ht : t ∈ IsLocalRing.maximalIdeal O)
include ht
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.PB
theorem _root_.solution : (shiftEquiv t ht).symm X = X - C t := by
  first
  | (show shift (-t) (neg_mem ht) X = X - C t
     rw [shift_X, _root_.map_neg, sub_eq_add_neg])
  | (rw [AlgEquiv.symm_apply_eq, _root_.map_sub, shiftEquiv_X,
      show shiftEquiv t ht (C t) = C t from algC (shiftEquiv t ht).toAlgHom t]
     ring)
end Formalism.MainNotions.N.FrobeniusPowerSeries.PB
