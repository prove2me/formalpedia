-- Prove2me | solution 1 for N4Code.linearWitness_w5
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:18:01.851218+00:00
-- url     : https://prove2.me/submissions/9c3d4dbe-469a-4cfa-8238-11527c1436c4

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_21.hex_eb.Thm_N4Code_linear_fiber_5
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} {a b c : ℕ} (ha : a ≤ n3) (hb : b ≤ n5) :
    w_i (linearCode n3 n5 n6) 5 (linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c) = b := by
  rw [w_i_eq_card_onesOn]
  unfold onesOn
  rw [linear_fiber_5]
  have hbij : ((Finset.univ : Finset (Fin (n3 + n5 + n6))).filter
      (fun u => n3 ≤ u.val ∧ u.val < n3 + n5)).filter
        (fun u => linearWitness (n3 := n3) (n5 := n5) (n6 := n6) a b c u = true) =
      (Finset.univ : Finset (Fin (n3 + n5 + n6))).filter
        (fun u => n3 ≤ u.val ∧ u.val < n3 + b) := by
    ext u
    simp [linearWitness]
    constructor
    · intro h
      rcases h with ⟨h1, h2⟩
      rcases h1 with ⟨h1a, h1b⟩
      rcases h2 with h2 | h2 | h2
      · omega
      · exact ⟨h2.1, h2.2⟩
      · omega
    · intro h
      exact ⟨⟨h.1, by omega⟩, Or.inr (Or.inl h)⟩
  rw [hbij]
  -- card of {u : n3 ≤ u.val < n3 + b} is b
  let f : Fin b → Fin (n3 + n5 + n6) := fun i => ⟨n3 + i.val, by omega⟩
  have hb2 : (Finset.univ.filter (fun u : Fin (n3 + n5 + n6) =>
      n3 ≤ u.val ∧ u.val < n3 + b)) =
      (Finset.univ : Finset (Fin b)).map ⟨f, by
        intro x y hxy
        apply Fin.ext
        have hv := congrArg Fin.val hxy
        simpa [f] using hv⟩ := by
    ext u
    constructor
    · intro hu
      have hu' : n3 ≤ u.val ∧ u.val < n3 + b := by simpa using hu
      have hmem : ⟨u.val - n3, by omega⟩ ∈ (Finset.univ : Finset (Fin b)) := by simp
      refine Finset.mem_map.mpr ⟨⟨u.val - n3, by omega⟩, hmem, ?_⟩
      apply Fin.ext
      change (f ⟨u.val - n3, by omega⟩).val = u.val
      simp [f]
      omega
    · intro hm
      rw [Finset.mem_map] at hm
      rcases hm with ⟨i, hi, hiu⟩
      have hv : (f i).val = u.val := congrArg Fin.val hiu
      have hval : n3 + i.val = u.val := by simpa [f] using hv
      have hge : n3 ≤ u.val := by omega
      have hlt : u.val < n3 + b := by omega
      simp [hge, hlt]
  rw [hb2, Finset.card_map]
  simp
end N4Code
