-- Prove2me | solution 1 for Erdos266.erdos_266
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:48:46.64855+00:00
-- url     : https://prove2.me/submissions/906c4421-0189-4200-8238-9dca69eec1e2

module
public import Definitions.hex_68.hex_f1.Def_Erdos266
public import Definitions.hex_b2.hex_ae.Def_Erdos266_Solution
public import Theorems.hex_26.hex_1b.Thm_Erdos266_erdos_266_rational_shifts
public import Theorems.hex_68.hex_e3.Thm_Erdos266_erdos_266_of_rationalShifts


set_option autoImplicit false
@[expose] public section
public section
open Erdos266
namespace Erdos266
theorem _root_.solution :
    ¬ ∀ (a : ℕ → ℕ), ((∀ n : ℕ, a n ≥ 1) ∧ Summable ((1 : ℝ) / a ·) →
      ∃ t ≥ (1 : ℕ), Irrational <| ∑' n, (1 : ℝ) / ((a n) + t)) :=
  erdos_266_of_rationalShifts erdos_266_rational_shifts
end Erdos266
