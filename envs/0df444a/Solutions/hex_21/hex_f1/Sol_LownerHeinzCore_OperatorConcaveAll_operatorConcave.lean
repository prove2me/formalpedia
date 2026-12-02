-- Prove2me | solution 1 for LownerHeinzCore.OperatorConcaveAll.operatorConcave
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:41:19.784222+00:00
-- url     : https://prove2.me/submissions/ed99169e-94a9-4b58-a5c5-bb8edc816865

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
omit 𝓐 [CStarAlgebra 𝓐] [PartialOrder 𝓐] [StarOrderedRing 𝓐] [Nontrivial 𝓐]
namespace LownerHeinzCore
namespace OperatorConcaveAll
theorem _root_.solution {f : ℝ → ℝ} (h : OperatorConcaveAll.{u} f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorConcave (𝓐 := 𝓑) f := h
end OperatorConcaveAll
end LownerHeinzCore
