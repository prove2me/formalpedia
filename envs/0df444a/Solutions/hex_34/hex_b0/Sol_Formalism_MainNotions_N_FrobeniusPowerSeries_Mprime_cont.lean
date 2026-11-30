-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.Mprime_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:25:03.743797+00:00
-- url     : https://prove2.me/submissions/da49650f-4843-42b5-9d49-914664a0891f

import Definitions.hex_ee.hex_af.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_MemPairOfMemSingle
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization
import Definitions.hex_80.hex_30.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_DvdCoeffsOfMemSpanDistinguished
import Theorems.hex_5e.hex_0a.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_ContM_iSup_le
import Theorems.hex_72.hex_a7.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_Mprime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries
open PowerSeries
variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
variable {ϖ : O} (hϖ : Irreducible ϖ)
include hϖ
namespace Formalism.MainNotions.N.FrobeniusPowerSeries
theorem _root_.solution {Xg : O⟦X⟧} (hX : IsDist Xg) (hD : 1 ≤ wdeg Xg) (I : Finset ℕ)
    (u : ℕ → O⟦X⟧) (hu : ∀ i ∈ I, IsUnit (u i)) (c : ℕ → O) (hc : ∀ i ∈ I, c i ≠ 0) (y : ℕ) :
    cont ϖ (Xg ^ y) (∑ i ∈ I, u i * C (c i) * Xg ^ i) =
      ⨅ i ∈ I.filter (· < y), IsDiscreteValuationRing.addVal O (c i) := by
  unfold cont
  have hm : ∀ k : ℕ, (∑ i ∈ I, u i * C (c i) * Xg ^ i) ∈ Ideal.span {C ϖ ^ k, Xg ^ y} ↔
      (k : ℕ∞) ≤ ⨅ i ∈ I.filter (· < y), IsDiscreteValuationRing.addVal O (c i) := by
    intro k
    rw [Set.pair_comm, Mprime hϖ hX hD I u hu c hc y k, le_iInf₂_iff]
    simp only [Finset.mem_filter]
    constructor
    · intro h i hi
      exact h i hi.1 hi.2
    · intro h i hi hiy
      exact h i ⟨hi, hiy⟩
  simp_rw [hm]
  exact ContM_iSup_le _
end Formalism.MainNotions.N.FrobeniusPowerSeries
