-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.prefixLe_sub_of_coeff_near
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:45:48.137875+00:00
-- url     : https://prove2.me/submissions/5147f23d-dbd2-401d-a369-2f0bd660173c

import Mathlib
import Definitions.hex_4a.hex_d7.Def_GroundTheory_PAdicHodge_ExtRobbaBounded
import Definitions.hex_4c.hex_ee.Def_GroundTheory_PAdicHodge_ExtRobbaLimit
import Theorems.hex_77.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_PrefixLe_mono
import Theorems.hex_d1.hex_6d.Thm_GroundTheory_PAdicHodge_TeichLift_coeffHolderExp_pos_le_one
import Theorems.hex_54.hex_4c.Thm_GroundTheory_PAdicHodge_TeichLift_coeffHolderExp_succ
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_69.hex_26.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_succ
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_b0.hex_ba.Thm_GroundTheory_PAdicHodge_TeichLift_inv_pow_pos_le_one
import Theorems.hex_da.hex_8d.Thm_GroundTheory_PAdicHodge_TeichLift_le_rpow_mix
import Theorems.hex_84.hex_bd.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_neg
import Theorems.hex_58.hex_01.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_sub
import Theorems.hex_79.hex_1d.Thm_GroundTheory_PAdicHodge_TeichLift_prefixLe_teich_add_sub_of_le
import Theorems.hex_7e.hex_7b.Thm_GroundTheory_PAdicHodge_TeichLift_rpow_mix_le
import Theorems.hex_e9.hex_cd.Thm_GroundTheory_PAdicHodge_TeichLift_tail_eq
import Theorems.hex_1a.hex_e8.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_succ_f7b410ef729e
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
import Theorems.hex_01.hex_4e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_eq_teich_add___mul_tail_16271f5c650a
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open Laurent Filter Topology
open GroundTheory.PAdicHodge.TeichLift
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (n : ℕ) : ∀ {x x' : Γ} {B δ : ℝ}, 0 ≤ δ → δ ≤ B →
    T.PrefixLe x n B → T.PrefixLe x' n B → (∀ m ≤ n, ‖T.coeff x' m - T.coeff x m‖ ≤ δ) →
      T.PrefixLe (x' - x) n (B ^ (1 - coeffHolderExp p n) * δ ^ coeffHolderExp p n) := by
  induction n with
  | zero =>
    intro x x' B δ hδ hδB _ _ hd m hm
    obtain rfl : m = 0 := by omega
    rw [coeff_zero, map_sub]
    have := hd 0 le_rfl
    rw [coeff_zero, coeff_zero] at this
    exact this.trans (le_rpow_mix hδ hδB (coeffHolderExp_pos_le_one 0).2)
  | succ n ih =>
    intro x x' B δ hδ hδB hx hx' hd m hm
    obtain ⟨hs0, hs1⟩ := inv_pow_pos_le_one (p := p) (n + 1)
    set s := ((p ^ (n + 1) : ℕ) : ℝ)⁻¹ with hsdef
    have hB0 : 0 ≤ B := hδ.trans hδB
    have hδ' : 0 ≤ B ^ (1 - s) * δ ^ s :=
      mul_nonneg (Real.rpow_nonneg hB0 _) (Real.rpow_nonneg hδ _)
    have hδδ' : δ ≤ B ^ (1 - s) * δ ^ s := le_rpow_mix hδ hδB hs1
    have hδ'B : B ^ (1 - s) * δ ^ s ≤ B := rpow_mix_le hδ hδB hs0.le hs1
    have hd0 : ‖T.red (x' - x)‖ ≤ δ := by
      have := hd 0 (Nat.zero_le _)
      rwa [coeff_zero, coeff_zero, ← map_sub] at this
    rcases m with _ | m
    · rw [coeff_zero]
      exact hd0.trans (le_rpow_mix hδ hδB (coeffHolderExp_pos_le_one _).2)
    set d := x' - x with hddef
    set H := T.teich (T.red x) + T.teich (T.red d) - T.teich (T.red x + T.red d) with hHdef
    have hH : T.red H = 0 := by rw [hHdef]; simp [red_teich]
    obtain ⟨h', hh'⟩ := T.red_eq_zero_iff.1 hH
    have htail : T.tail (x + d) = T.tail x + (T.tail d + h') := by
      refine T.tail_eq (a := T.red x + T.red d) ?_
      have ex := T.eq_teich_add_π_mul_tail x
      have ey := T.eq_teich_add_π_mul_tail d
      calc x + d = T.teich (T.red x) + T.π * T.tail x + (T.teich (T.red d) + T.π * T.tail d) := by
            rw [← ex, ← ey]
        _ = T.teich (T.red x + T.red d) + H + T.π * T.tail x + T.π * T.tail d := by
            rw [hHdef]; ring
        _ = _ := by rw [hh']; ring
    have hxd : x + d = x' := by rw [hddef]; ring
    rw [hxd] at htail
    have hHb : T.PrefixLe H (n + 1) (B ^ (1 - s) * δ ^ s) := by
      have := T.prefixLe_teich_add_sub_of_le (hx 0 (Nat.zero_le _)) hd0 hδ hδB (n + 1)
      have e : H = -(T.teich (T.red x + T.red d) - T.teich (T.red x) - T.teich (T.red d)) := by
        rw [hHdef]; ring
      rw [e]; exact T.prefixLe_neg this
    have hh'b : T.PrefixLe h' n (B ^ (1 - s) * δ ^ s) := fun i hi => by
      rw [← T.coeff_π_mul_succ, ← hh']; exact hHb (i + 1) (by omega)
    have hxt : T.PrefixLe (T.tail x) n B := fun i hi => by
      rw [← coeff_succ]; exact hx (i + 1) (by omega)
    have hx't : T.PrefixLe (T.tail x') n B := fun i hi => by
      rw [← coeff_succ]; exact hx' (i + 1) (by omega)
    have hdt : ∀ i ≤ n, ‖T.coeff (T.tail x') i - T.coeff (T.tail x) i‖ ≤ B ^ (1 - s) * δ ^ s :=
      fun i hi => by rw [← coeff_succ, ← coeff_succ]; exact (hd (i + 1) (by omega)).trans hδδ'
    have hI := ih hδ' hδ'B hxt hx't hdt
    have htd : T.tail d = (T.tail x' - T.tail x) - h' := by rw [htail]; ring
    have hmix : B ^ (1 - s) * δ ^ s ≤
        B ^ (1 - coeffHolderExp p n) * (B ^ (1 - s) * δ ^ s) ^ coeffHolderExp p n :=
      le_rpow_mix hδ' hδ'B (coeffHolderExp_pos_le_one n).2
    have hfin := T.prefixLe_sub hI (hh'b.mono hmix)
    rw [coeff_succ, htd]
    refine (hfin m (by omega)).trans (le_of_eq ?_)
    obtain ⟨ht0, ht1⟩ := coeffHolderExp_pos_le_one (p := p) n
    have hne : 1 - coeffHolderExp p n + (1 - s) * coeffHolderExp p n ≠ 0 := by
      have : s * coeffHolderExp p n ≤ s := mul_le_of_le_one_right hs0.le ht1
      have hs2 : s < 1 := by
        rw [hsdef]
        have h2 : (1 : ℝ) < ((p ^ (n + 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_lt_pow (by omega) hp.out.one_lt
        exact inv_lt_one_of_one_lt₀ h2
      nlinarith
    rw [Real.mul_rpow (Real.rpow_nonneg hB0 _) (Real.rpow_nonneg hδ _), ← Real.rpow_mul hB0,
      ← Real.rpow_mul hδ, ← mul_assoc, ← Real.rpow_add' hB0 hne, coeffHolderExp_succ]
    congr 2 <;> ring
end GroundTheory.PAdicHodge.TeichLift
