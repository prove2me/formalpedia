-- Prove2me | solution 1 for N4Code.w5_flip35
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:34:53.158553+00:00
-- url     : https://prove2.me/submissions/0e91da21-8b6b-40bf-ab7d-d76b51f44e95

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_21.hex_eb.Thm_N4Code_linear_fiber_5
import Theorems.hex_88.hex_c2.Thm_N4Code_linear_count_5
import Theorems.hex_d3.hex_44.Thm_N4Code_fiber_card_eq_count
import Theorems.hex_7f.hex_1b.Thm_N4Code_w_i_eq_card_onesOn


set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (y : Word (n3 + n5 + n6)) :
    w_i (linearCode n3 n5 n6) 5 (flip35 y) = n5 - w_i (linearCode n3 n5 n6) 5 y := by
  let C := linearCode n3 n5 n6
  have hfib : fiber C 5 = (Finset.univ : Finset (Fin (n3 + n5 + n6))).filter
      (fun t => n3 ≤ t.val ∧ t.val < n3 + n5) := by
    simpa [C] using linear_fiber_5 (n3 := n3) (n5 := n5) (n6 := n6)
  have hsubset : (Finset.univ.filter fun t : Fin (n3 + n5 + n6) => n3 ≤ t.val ∧ t.val < n3 + n5) ⊆
      Finset.univ.filter fun t : Fin (n3 + n5 + n6) => t.val < n3 + n5 := by
    intro t ht
    simp at ht ⊢
    omega
  have hones : onesOn (fiber C 5) (flip35 y) = (fiber C 5) \ onesOn (fiber C 5) y := by
    ext t
    rw [Finset.mem_sdiff]
    constructor
    · intro ht
      have htC : t ∈ fiber C 5 := (Finset.mem_filter.mp ht).1
      have hflip : flip35 y t = true := (Finset.mem_filter.mp ht).2
      have ht5 : n3 ≤ t.val ∧ t.val < n3 + n5 := by
        have hmem : t ∈ (Finset.univ.filter fun t : Fin (n3 + n5 + n6) => n3 ≤ t.val ∧ t.val < n3 + n5) := by
          simpa [hfib] using htC
        exact (Finset.mem_filter.mp hmem).2
      have htflip : t.val < n3 + n5 := ht5.2
      constructor
      · exact htC
      · intro hty
        have hy : y t = true := (Finset.mem_filter.mp hty).2
        have : flip35 y t = !(y t) := by simp [flip35, htflip]
        simp [this, hy] at hflip
    · intro ht
      have htC : t ∈ fiber C 5 := ht.1
      have htny : t ∉ onesOn (fiber C 5) y := ht.2
      have ht5 : n3 ≤ t.val ∧ t.val < n3 + n5 := by
        have hmem : t ∈ (Finset.univ.filter fun t : Fin (n3 + n5 + n6) => n3 ≤ t.val ∧ t.val < n3 + n5) := by
          simpa [hfib] using htC
        exact (Finset.mem_filter.mp hmem).2
      have htflip : t.val < n3 + n5 := ht5.2
      have hy : y t = false := by
        by_contra h
        have hyt : y t = true := by
          cases hb : y t
          · exfalso; exact h hb
          · rfl
        exact htny (Finset.mem_filter.mpr ⟨htC, hyt⟩)
      exact Finset.mem_filter.mpr ⟨htC, by simp [flip35, htflip, hy]⟩
  have hcard := congrArg Finset.card hones
  rw [← w_i_eq_card_onesOn] at hcard
  have hcard' : ((fiber C 5) \ onesOn (fiber C 5) y).card =
      (fiber C 5).card - (onesOn (fiber C 5) y).card := by
    rw [Finset.card_sdiff]
    have hsub2 : onesOn (fiber C 5) y ⊆ fiber C 5 := by
      intro t ht
      exact (Finset.mem_filter.mp ht).1
    have heq : onesOn (fiber C 5) y ∩ fiber C 5 = onesOn (fiber C 5) y :=
      Finset.inter_eq_left.mpr hsub2
    rw [heq]
  rw [hcard'] at hcard
  have hcount : (fiber C 5).card = n5 := by
    simpa [C] using (fiber_card_eq_count (linearCode n3 n5 n6) 5).trans
      (linear_count_5 (n3 := n3) (n5 := n5) (n6 := n6))
  rw [w_i_eq_card_onesOn, hcount] at hcard
  exact hcard
end N4Code
