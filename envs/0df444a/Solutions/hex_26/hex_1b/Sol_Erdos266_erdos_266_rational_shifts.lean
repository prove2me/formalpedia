-- Prove2me | solution 1 for Erdos266.erdos_266_rational_shifts
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:41:39.105333+00:00
-- url     : https://prove2.me/submissions/dd7d58fb-dede-4394-9683-735f431c3472

module
public import Definitions.hex_68.hex_f1.Def_Erdos266
public import Definitions.hex_b2.hex_ae.Def_Erdos266_Solution
public import Theorems.hex_07.hex_82.Thm_Erdos266_construction_exists
public import Theorems.hex_d9.hex_41.Thm_Erdos266_rational_shifts_of_construction


set_option autoImplicit false
@[expose] public section
public section
open Erdos266
namespace Erdos266
theorem _root_.solution :
    ∃ a : ℕ → ℕ, StrictMono a ∧ a 0 ≥ 1 ∧
      (∀ t : ℚ, (¬ ∃ n : ℕ, t = -(a n)) →
        (∃ q : ℚ, HasSum (fun n : ℕ => ((1 : ℝ) / ((a n) + t))) q)) :=
  rational_shifts_of_construction construction_exists
end Erdos266
