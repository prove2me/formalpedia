-- Prove2me | solution 1 for FactorialHypergraph.mem_goodSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T15:08:42.320968+00:00
-- url     : https://prove2.me/submissions/f0427d25-2e46-45cd-8312-27d78a6b3b8d

import Mathlib
import Definitions.hex_d8.hex_c5.Def_FactorialHypergraph_Definitions

set_option autoImplicit true
open FactorialHypergraph
open Finset
open scoped Classical
namespace FactorialHypergraph
theorem _root_.solution {L n : ℕ} :
    n ∈ goodSet L ↔
      (2 * L.factorial < n ∧ n ≤ (L + 1).factorial) ∧
      IsRough L n ∧
      ∀ k, 1 ≤ k → k ≤ L → ¬ (n - k.factorial).Prime ∧ 1 < n - k.factorial := by
  simp [goodSet, Finset.mem_filter, Finset.mem_Ioc, and_assoc]
end FactorialHypergraph
