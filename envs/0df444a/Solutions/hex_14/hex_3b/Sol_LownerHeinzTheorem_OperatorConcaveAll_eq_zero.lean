-- Prove2me | solution 1 for LownerHeinzTheorem.OperatorConcaveAll.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:42.999439+00:00
-- url     : https://prove2.me/submissions/86c0ee65-79ac-48b3-ac22-4f4af229b6e1

import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Mathlib.Analysis.InnerProductSpace.PiL2
import Definitions.hex_7d.hex_8b.Def_Quantum_TraceInequality_LownerHeinz_GlobalDegeneracy
import Theorems.hex_41.hex_c7.Thm_LownerHeinzCore_OperatorConvex_eq_zero_of_nontrivial
import Theorems.hex_d4.hex_ba.Thm_LownerHeinzCore_OperatorConcave_eq_zero_of_nontrivial

set_option autoImplicit true
open CFC
open LownerHeinzTheorem
universe u
namespace LownerHeinzTheorem
namespace OperatorConcaveAll
theorem _root_.solution {f : ℝ → ℝ} (hf : OperatorConcaveAll.{u} f) : f = 0 := by
  exact funext (LownerHeinzCore.OperatorConcave.eq_zero_of_nontrivial
    (hf (K := EuclideanSpace ℂ (ULift.{u} Unit))))
end OperatorConcaveAll
end LownerHeinzTheorem
