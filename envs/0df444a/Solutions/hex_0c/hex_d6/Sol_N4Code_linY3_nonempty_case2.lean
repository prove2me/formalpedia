-- Prove2me | solution 1 for N4Code.linY3_nonempty_case2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:39:28.993637+00:00
-- url     : https://prove2.me/submissions/9a0b444d-eb36-4e56-802e-466465ef3242

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_bf.hex_20.Thm_N4Code_linY3_witness_odd
import Theorems.hex_51.hex_72.Thm_N4Code_linY3_witness_even

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3 : n3 ≥ 2) (hpar : SameParity n3 n5 n6) :
    ∃ y : Word (n3 + n5 + n6), linY3 (linearCode n3 n5 n6) ⟨0, by omega⟩ y := by
  by_cases hn3e : Even n3
  · have hn5e : Even n5 := hpar.1.mp hn3e
    have hn6e : Even n6 := hpar.2.mp hn5e
    exact linY3_witness_even hn3e hn5e hn6e (by omega)
  · have hn3o : Odd n3 := Nat.not_even_iff_odd.mp hn3e
    have hn5o : Odd n5 := Nat.not_even_iff_odd.mp (mt hpar.1.mpr hn3e)
    have hn6o : Odd n6 := Nat.not_even_iff_odd.mp (mt hpar.2.mpr (mt hpar.1.mpr hn3e))
    have hn3ge : 3 ≤ n3 := by
      rcases hn3o with ⟨k, hk⟩
      omega
    exact linY3_witness_odd hn3o hn5o hn6o hn3ge
end N4Code
