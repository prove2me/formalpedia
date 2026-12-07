-- Prove2me | solution 2 for LownerHeinzCore.operatorConcaveOn_iff_operatorConvexOn_neg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:25:12.323135+00:00
-- url     : https://prove2.me/submissions/b47c45c4-9bd3-4c92-bcd9-27e0c43765e2

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.LinearAlgebra.Matrix.PosDef
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
set_option autoImplicit true
open LownerHeinzCore
universe u
open CFC
variable {𝓐 : Type u}
variable [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐]
variable [Nontrivial 𝓐]
omit [StarOrderedRing 𝓐] [Nontrivial 𝓐]
theorem solution (s : Set ℝ) (f : ℝ → ℝ) :
    OperatorConcaveOn (𝓐 := 𝓐) s f ↔ OperatorConvexOn (𝓐 := 𝓐) s (fun x ↦ -f x) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
