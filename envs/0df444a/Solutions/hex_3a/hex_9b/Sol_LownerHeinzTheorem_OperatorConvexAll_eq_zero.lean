-- Prove2me | solution 1 for LownerHeinzTheorem.OperatorConvexAll.eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T01:00:39.173725+00:00
-- url     : https://prove2.me/submissions/94b07048-591d-4c80-84bc-58946a7d7669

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
namespace OperatorConvexAll
theorem _root_.solution {f : ℝ → ℝ} (hf : OperatorConvexAll.{u} f) : f = 0 := by
  exact funext (LownerHeinzCore.OperatorConvex.eq_zero_of_nontrivial
    (hf (K := EuclideanSpace ℂ (ULift.{u} Unit))))
end OperatorConvexAll
end LownerHeinzTheorem
