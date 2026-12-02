-- Prove2me | solution 1 for UpperTheory.N.LocNum.cTB_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:11:56.562909+00:00
-- url     : https://prove2.me/submissions/fb16258a-d8ad-4574-9753-12bf1678b313

import Mathlib
import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_5f.hex_4e.Def_Development_AutomorphicArithmetic_ResidueCharacters_FiniteRoots
import Definitions.hex_ef.hex_1d.Def_Development_AutomorphicArithmetic_ResidueCharacters_LocNum
import Theorems.hex_69.hex_ac.Thm_UpperTheory_N_LocNum_cLL_le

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
theorem _root_.solution (l N h n t e vd g : ℕ) (hl : l.Prime) (U : Finset ℤ) (U' : Set ℤ) (hU : U' ⊆ U) (hn : U.card ≤ n)
    (hb : ∀ u ∈ U, -(h : ℤ) ≤ u ∧ u ≤ h) (he : e < t) (ht : t ≤ h) (hvd : vd ≤ LocalSituation.mN l (sN l N) (h + h))
    (hg : g ≤ Nat.log l N + 1) :
    LocalSituation.cTB l (sN l N) e 0 (LocalSituation.cLL l (LocalSituation.mN l (sN l N) (h + h)) vd U' 0 ((e : ℤ) + 1)) + g ≤ cBL l N h n t := by
  have h3 := cLL_le l N h n (e + 1) vd hl U U' hU hn hb (by omega) hvd
  push_cast at h3
  have hs : 1 ≤ sN l N := le_max_left _ _
  have hL : lamN l N h = sN l N + Nat.log l (2 * h) + Nat.log l N + 1 := rfl
  have hv1 : padicValNat l e ≤ e := (padicValNat_le_nat_log e).trans (Nat.log_le_self _ _)
  have hv2 : padicValNat l (e + 1) ≤ e + 1 := (padicValNat_le_nat_log _).trans (Nat.log_le_self _ _)
  have hd : e / (l - 1) ≤ e := Nat.div_le_self _ _
  unfold LocalSituation.cTB cBL
  set L := lamN l N h
  set c := LocalSituation.cLL l (LocalSituation.mN l (sN l N) (h + h)) vd U' 0 ((e : ℤ) + 1)
  have hL1 : 1 ≤ L := by omega
  have hsL : sN l N ≤ L := by omega
  have hgL : g ≤ L := by omega
  have hm1 : (e + 1) * (3 * (n + 1) * L) ≤ t * (3 * (n + 1) * L) := Nat.mul_le_mul_right _ (by omega)
  have hm2 : (e + 2) * sN l N ≤ (t + 1) * L := Nat.mul_le_mul (by omega) hsL
  have hX : (t + 1) * L ≤ (t + 1) * (n + 1) * L := by
    calc (t + 1) * L = 1 * ((t + 1) * L) := by ring
      _ ≤ (n + 1) * ((t + 1) * L) := Nat.mul_le_mul_right _ (by omega)
      _ = (t + 1) * (n + 1) * L := by ring
  have hY : t + 1 ≤ (t + 1) * L := by
    calc t + 1 = (t + 1) * 1 := by ring
      _ ≤ (t + 1) * L := Nat.mul_le_mul_left _ hL1
  have hV : L ≤ (t + 1) * L := by
    calc L = 1 * L := by ring
      _ ≤ (t + 1) * L := Nat.mul_le_mul_right _ (by omega)
  have hZ : t * (3 * (n + 1) * L) ≤ 3 * ((t + 1) * (n + 1) * L) := by
    have : t * (3 * (n + 1) * L) = 3 * (t * (n + 1) * L) := by ring
    rw [this]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_right
    exact Nat.mul_le_mul_right _ (by omega)
  have hW : 40 * (t + 1) * (n + 1) * L = 40 * ((t + 1) * (n + 1) * L) := by ring
  rw [hW]
  omega
end UpperTheory.N.LocNum
