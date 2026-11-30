-- Prove2me | solution 1 for FactorialHypergraph.smallCofactorSieve_conditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:35:33.529586+00:00
-- url     : https://prove2.me/submissions/9d26ee96-614b-41a3-a2a4-9659f5d3e302

import Definitions.hex_62.hex_72.Def_FactorialHypergraph_A2Assembly
import Definitions.hex_20.hex_fb.Def_FactorialHypergraph_A3Main
import Definitions.hex_4c.hex_31.Def_FactorialHypergraph_MainConditional
import Definitions.hex_54.hex_55.Def_FactorialHypergraph_Assembly
import Theorems.hex_4a.hex_04.Thm_FactorialHypergraph_smallCofactorSieve_of_inputs


set_option autoImplicit true
open FactorialHypergraph
namespace FactorialHypergraph
theorem _root_.solution (hs : UpperBoundSieveDimOne) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ L₀ : ℕ, ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      ∀ L : ℕ, L₀ ≤ L →
        ((smallCofactorSet α L).card : ℝ)
          ≤ C₀ * (α * L + (L : ℝ) / Real.log L + (L : ℝ) ^ ((1 + α) / 2) * (Real.log L) ^ 2) :=
  smallCofactorSieve_of_inputs hs
end FactorialHypergraph
