-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension.re_le_sq_of_sqrt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:25:42.758327+00:00
-- url     : https://prove2.me/submissions/6059c4a1-95f9-448a-835f-2e5098345c30

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_5c.hex_4d.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_GramSt
import Definitions.hex_57.hex_d9.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_HadStA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
open NumberField Module ReciprocityTheory.GeometryOfNumbersTheory
open scoped ComplexOrder
variable {K : Type*} [Field K] [NumberField K]
  {V : Type*} [AddCommGroup V] [Module K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
  {V' : Type*} [AddCommGroup V'] [Module K V'] [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
namespace ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
theorem _root_.solution {x l : ℝ} (h : Real.sqrt x ≤ l) : x ≤ l ^ 2 := by
  rcases le_or_gt 0 x with hx | hx
  · have h0 := Real.sqrt_nonneg x
    calc x = Real.sqrt x ^ 2 := (Real.sq_sqrt hx).symm
      _ ≤ l ^ 2 := by gcongr
  · nlinarith [sq_nonneg l]
end ReciprocityTheory.GeometryOfNumbersTheory.HadamardFrameExtension
