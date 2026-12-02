-- Prove2me | solution 1 for LownerHeinzCore.OperatorAntitoneAll.operatorAntitone
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:40:56.213155+00:00
-- url     : https://prove2.me/submissions/29c6c951-be87-4e86-adf0-8bbe3b7fcbfe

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
namespace OperatorAntitoneAll
theorem _root_.solution {f : ℝ → ℝ} (h : OperatorAntitoneAll.{u} f)
    {𝓑 : Type u} [CStarAlgebra 𝓑] [PartialOrder 𝓑] [StarOrderedRing 𝓑]
    [ContinuousFunctionalCalculus ℝ 𝓑 IsSelfAdjoint] :
    OperatorAntitone (𝓐 := 𝓑) f := h
end OperatorAntitoneAll
end LownerHeinzCore
