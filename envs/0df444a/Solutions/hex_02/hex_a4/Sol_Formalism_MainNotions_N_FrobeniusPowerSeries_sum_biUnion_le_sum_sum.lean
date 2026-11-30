-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.sum_biUnion_le_sum_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:42:43.315848+00:00
-- url     : https://prove2.me/submissions/59f185dd-f8a1-4e34-8deb-d049d4f3b0bb

import Mathlib
import Definitions.hex_0d.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_ExistsSumPadicValIntWindowEq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open Finset
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {ι : Type*} [DecidableEq ι] (s : Finset ι) (t : ι → Finset ℤ)
    (f : ℤ → ℕ) : ∑ i ∈ s.biUnion t, f i ≤ ∑ k ∈ s, ∑ i ∈ t k, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k s hk ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hk]
    have h : ∑ x ∈ t k ∪ s.biUnion t, f x + ∑ x ∈ t k ∩ s.biUnion t, f x =
        ∑ x ∈ t k, f x + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
    omega
end Formalism.MainNotions.N.FrobeniusPowerSeries
