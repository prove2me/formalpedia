-- Prove2me | solution 1 for LownerHeinzCore.operatorConcaveOn_iff_operatorConvexOn_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:40:39.918307+00:00
-- url     : https://prove2.me/submissions/b7c4bd78-c461-4e9f-bb9f-bb49222b3e2a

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
namespace LownerHeinzCore
theorem _root_.solution (s : Set ℝ) (f : ℝ → ℝ) :
    OperatorConcaveOn (𝓐 := 𝓐) s f ↔ OperatorConvexOn (𝓐 := 𝓐) s (fun x ↦ -f x) :=
  Iff.rfl
end LownerHeinzCore
