-- Prove2me | solution 1 for FiniteLPDuality.farkas_rat
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T03:00:57.297901+00:00
-- url     : https://prove2.me/submissions/a1ed764d-8d1e-411f-bb5f-42cb9109247a

module
public import Mathlib
public import Definitions.hex_07.hex_c4.Def_ErdosPaperI_Sharp
public import Definitions.hex_ec.hex_21.Def_ErdosPaperI_SimpleGraphBridge
public import Definitions.hex_ff.hex_5d.Def_ErdosPaperI_StrongDuality
public import Definitions.hex_f4.hex_c6.Def_ErdosPaperI_Solution
public import Theorems.hex_9b.hex_ab.Thm_FiniteLP_Rat_farkas


set_option autoImplicit true
@[expose] public section
public section
open FiniteLPDuality
namespace FiniteLPDuality
theorem _root_.solution {J N : Type*} [Fintype J] [Fintype N] (M : J → N → ℚ) (b : J → ℚ) :
    (∃ x : N → ℚ, ∀ j, ∑ k, M j k * x k ≤ b j) ∨
      ∃ y : J → ℚ, (∀ j, 0 ≤ y j) ∧ (∀ k, ∑ j, y j * M j k = 0) ∧ ∑ j, y j * b j < 0 :=
  FiniteLP.Rat.farkas M b
end FiniteLPDuality
