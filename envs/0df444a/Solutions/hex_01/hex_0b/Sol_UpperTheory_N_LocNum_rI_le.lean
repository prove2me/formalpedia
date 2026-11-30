-- Prove2me | solution 1 for UpperTheory.N.LocNum.rI_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:32:43.239143+00:00
-- url     : https://prove2.me/submissions/8b127443-b210-4bcc-9b9b-df727140ebdf

import Mathlib
import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions
open UpperTheory UpperTheory.N UpperTheory.N.LocNum
namespace UpperTheory.N.LocNum
theorem _root_.solution (l m h n : ℕ) (hl : l.Prime) (U : Finset ℤ) (U' : Set ℤ) (hU : U' ⊆ U) (hn : U.card ≤ n)
    (hb : ∀ u ∈ U, -(h : ℤ) ≤ u ∧ u ≤ h) (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ h) :
    LocalSituation.rI l m U' i ≤ n * (m + Nat.log l (2 * h)) := by
  classical
  have hfin : U'.Finite := (U.finite_toSet).subset hU
  unfold LocalSituation.rI
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  have hsub : hfin.toFinset ⊆ U := by
    intro x hx
    exact hU ((Set.Finite.mem_toFinset hfin).1 hx)
  have hcard : hfin.toFinset.card ≤ n := (Finset.card_le_card hsub).trans hn
  have hterm : ∀ u ∈ hfin.toFinset, (∑ᶠ (_ : u ≠ i), (m + LocalSituation.vZ l (u - i))) ≤ m + Nat.log l (2 * h) := by
    intro u hu
    rw [finsum_eq_if]
    split_ifs with hui
    · have huU := hsub hu
      obtain ⟨hb1, hb2⟩ := hb u huU
      have hz : (u - i).natAbs ≤ 2 * h := by omega
      have hv : LocalSituation.vZ l (u - i) ≤ Nat.log l (2 * h) := by
        unfold LocalSituation.vZ padicValInt
        exact (padicValNat_le_nat_log _).trans (Nat.log_mono_right hz)
      omega
    · exact Nat.zero_le _
  calc ∑ u ∈ hfin.toFinset, (∑ᶠ (_ : u ≠ i), (m + LocalSituation.vZ l (u - i)))
      ≤ hfin.toFinset.card • (m + Nat.log l (2 * h)) := Finset.sum_le_card_nsmul _ _ _ hterm
    _ = hfin.toFinset.card * (m + Nat.log l (2 * h)) := by rw [smul_eq_mul]
    _ ≤ n * (m + Nat.log l (2 * h)) := Nat.mul_le_mul_right _ hcard
end UpperTheory.N.LocNum
