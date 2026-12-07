-- Prove2me | solution 2 for HansenPedersen.Internal.offDiagCLM_mul_diagMapCLM
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:09:17.684215+00:00
-- url     : https://prove2.me/submissions/b0792ddc-722a-48df-8943-b57532246d28

import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
set_option autoImplicit true
open HansenPedersen
universe u
open CFC MeasureTheory
open scoped Topology CStarAlgebra
open Filter
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [ContinuousFunctionalCalculus ℝ (L ℋ) IsSelfAdjoint] [Nontrivial (L ℋ)]
open HansenPedersen.Internal
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
variable {L' : Type*} [NormedAddCommGroup L'] [InnerProductSpace ℂ L'] [CompleteSpace L']
omit [CompleteSpace K]
theorem solution (a b c d : K →L[ℂ] K) :
    offDiagCLM a b * diagMapCLM c d = offDiagCLM (a * d) (b * c) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
