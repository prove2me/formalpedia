-- Prove2me | solution 1 for N4Code.replace_linear_3_5_equiv
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:11.449151+00:00
-- url     : https://prove2.me/submissions/af88f2ee-e167-4c6b-be8d-e9951857df4f

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_4a.hex_9b.Thm_N4Code_cast_code_apply

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution (n3 n5 n6 : ℕ) (hn3 : 0 < n3) :
    let n := n3 + n5 + n6
    Equivalent (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5)
      (cast (congrArg Code (by omega : (n3 - 1) + (n5 + 1) + n6 = n))
        (linearCode (n3 - 1) (n5 + 1) n6)) := by
  intro n
  let h : (n3 - 1) + (n5 + 1) + n6 = n := by omega
  let t0 : Fin n := ⟨0, by omega⟩
  let t1 : Fin n := ⟨n3 - 1, by omega⟩
  refine ⟨Equiv.refl (Fin 4), Equiv.swap t0 t1, fun _ => false, ?_⟩
  intro t
  have hcast : (cast (congrArg Code h) (linearCode (n3 - 1) (n5 + 1) n6)) (Equiv.swap t0 t1 t) =
      (linearCode (n3 - 1) (n5 + 1) n6) (Fin.cast h.symm (Equiv.swap t0 t1 t)) := by
    exact cast_code_apply h (linearCode (n3 - 1) (n5 + 1) n6) (Equiv.swap t0 t1 t)
  rw [hcast]
  have hval : ∀ x : Fin n, (Fin.cast h.symm x).val = x.val := by
    intro x
    rfl
  by_cases ht0 : t = t0
  · subst ht0
    have hswap : Equiv.swap t0 t1 t0 = t1 := Equiv.swap_apply_left t0 t1
    rw [hswap]
    have hL : (linearCode (n3 - 1) (n5 + 1) n6) (Fin.cast h.symm t1) = col5 := by
      have huval : (Fin.cast h.symm t1).val = n3 - 1 := by
        rw [hval]
      have hlt : n3 - 1 < (n3 - 1) + (n5 + 1) := by omega
      change (if (Fin.cast h.symm t1).val < n3 - 1 then col3
        else if (Fin.cast h.symm t1).val < (n3 - 1) + (n5 + 1) then col5 else col6) = col5
      rw [huval]
      simp [hlt]
    have hR : replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5 t0 = col5 := by
      simp [replaceColumn, t0]
    simpa [hL, hR, t0, rowPermute]
  · by_cases ht1 : t = t1
    · subst ht1
      have hswap : Equiv.swap t0 t1 t1 = t0 := Equiv.swap_apply_right t0 t1
      rw [hswap]
      have ht1ne0 : n3 - 1 ≠ 0 := by
        intro hz
        apply ht0
        apply Fin.ext
        simp [t0, t1, hz]
      have hn3ge2 : 2 ≤ n3 := by omega
      have hL : (linearCode (n3 - 1) (n5 + 1) n6) (Fin.cast h.symm t0) = col3 := by
        have huval : (Fin.cast h.symm t0).val = 0 := by
          rw [hval]
        have hlt : 0 < n3 - 1 := by omega
        change (if (Fin.cast h.symm t0).val < n3 - 1 then col3
          else if (Fin.cast h.symm t0).val < (n3 - 1) + (n5 + 1) then col5 else col6) = col3
        rw [huval]
        simp [hlt]
      have hR : replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5 t1 = col3 := by
        have ht0' : t1 ≠ ⟨0, by omega⟩ := by
          intro h
          apply ht0
          simpa [t0] using h
        have hcol3 : linearCode n3 n5 n6 t1 = col3 := by
          have hlt : n3 - 1 < n3 := by omega
          simp [linearCode, t1, hlt]
        simp [replaceColumn, ht0', hcol3]
      simpa [hL, hR, t0, rowPermute]
    · have hswap : Equiv.swap t0 t1 t = t := Equiv.swap_apply_of_ne_of_ne ht0 ht1
      rw [hswap]
      have huval : (Fin.cast h.symm t).val = t.val := by
        rw [hval]
      by_cases ht3 : t.val < n3 - 1
      · have hL : (linearCode (n3 - 1) (n5 + 1) n6) (Fin.cast h.symm t) = col3 := by
          simp [linearCode, ht3]
        have hR : linearCode n3 n5 n6 t = col3 := by
          have h3 : t.val < n3 := by omega
          simp [linearCode, h3]
        have ht0' : t ≠ ⟨0, by omega⟩ := by
          intro h
          apply ht0
          simpa [t0] using h
        have hRp : rowPermute (Equiv.refl (Fin 4))
            (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5 t) = col3 := by
          have hrc : replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5 t =
              linearCode n3 n5 n6 t := by
            simp [replaceColumn, ht0']
          rw [hrc, hR]
          rfl
        exact (hL.trans hRp.symm)
      · have hge3 : n3 - 1 ≤ t.val := by omega
        have ht1' : t.val ≠ n3 - 1 := by
          intro h
          apply ht1
          apply Fin.ext
          simpa [t1] using h
        have hge3' : n3 ≤ t.val := by omega
        by_cases ht5 : t.val < (n3 - 1) + (n5 + 1)
        · have hL : (linearCode (n3 - 1) (n5 + 1) n6) (Fin.cast h.symm t) = col5 := by
            have hnot3 : ¬ t.val < n3 - 1 := not_lt_of_ge hge3
            simp [linearCode, hnot3, ht5]
          have hR : linearCode n3 n5 n6 t = col5 := by
            have hlt5 : t.val < n3 + n5 := by omega
            have hnot3' : ¬ t.val < n3 := not_lt_of_ge hge3'
            simp [linearCode, hnot3', hlt5]
          have ht0' : t ≠ ⟨0, by omega⟩ := by
            intro h
            apply ht0
            simpa [t0] using h
          have hRp : rowPermute (Equiv.refl (Fin 4))
              (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5 t) = col5 := by
            have hrc : replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5 t =
                linearCode n3 n5 n6 t := by
              simp [replaceColumn, ht0']
            rw [hrc, hR]
            rfl
          exact (hL.trans hRp.symm)
        · have hge5 : (n3 - 1) + (n5 + 1) ≤ t.val := by omega
          have hge5' : n3 + n5 ≤ t.val := by omega
          have hL : (linearCode (n3 - 1) (n5 + 1) n6) (Fin.cast h.symm t) = col6 := by
            have hnot3 : ¬ t.val < n3 - 1 := not_lt_of_ge hge3
            have hnot5 : ¬ t.val < (n3 - 1) + (n5 + 1) := not_lt_of_ge hge5
            simp [linearCode, hnot3, hnot5]
          have hR : linearCode n3 n5 n6 t = col6 := by
            have hnot3' : ¬ t.val < n3 := not_lt_of_ge hge3'
            have hnot5' : ¬ t.val < n3 + n5 := not_lt_of_ge hge5'
            simp [linearCode, hnot3', hnot5']
          have ht0' : t ≠ ⟨0, by omega⟩ := by
            intro h
            apply ht0
            simpa [t0] using h
          have hRp : rowPermute (Equiv.refl (Fin 4))
              (replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5 t) = col6 := by
            have hrc : replaceColumn (linearCode n3 n5 n6) ⟨0, by omega⟩ col5 t =
                linearCode n3 n5 n6 t := by
              simp [replaceColumn, ht0']
            rw [hrc, hR]
            rfl
          exact (hL.trans hRp.symm)
end N4Code
