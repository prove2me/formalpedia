-- Prove2me | solution 1 for N4Code.card_fin_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:33:34.808603+00:00
-- url     : https://prove2.me/submissions/71a5054c-f6bd-4adc-b072-a1aa35ddbea4

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {a m n : ℕ} (h : a + m ≤ n) :
    (Finset.univ.filter (fun t : Fin n => a ≤ t.val ∧ t.val < a + m)).card = m := by
  let f : Fin m → Fin n := fun i => ⟨a + i.val, by omega⟩
  have hbij : (Finset.univ.filter (fun t : Fin n => a ≤ t.val ∧ t.val < a + m)) =
      (Finset.univ : Finset (Fin m)).map ⟨f, by
        intro x y hxy
        apply Fin.ext
        have hv := congrArg Fin.val hxy
        simpa [f] using hv⟩ := by
    ext t
    constructor
    · intro ht
      have ht' : a ≤ t.val ∧ t.val < a + m := by simpa using ht
      have hmem : ⟨t.val - a, by omega⟩ ∈ (Finset.univ : Finset (Fin m)) := by simp
      refine Finset.mem_map.mpr ⟨⟨t.val - a, by omega⟩, hmem, ?_⟩
      apply Fin.ext
      change (f ⟨t.val - a, by omega⟩).val = t.val
      simp [f]
      omega
    · intro hm
      rw [Finset.mem_map] at hm
      rcases hm with ⟨i, hi, hti⟩
      have hv : a + i.val = t.val := by
        change (f i).val = t.val
        exact congrArg Fin.val hti
      have hge : a ≤ t.val := by omega
      have hlt : t.val < a + m := by omega
      simp [hge, hlt]
  rw [hbij, Finset.card_map]
  simp
end N4Code
