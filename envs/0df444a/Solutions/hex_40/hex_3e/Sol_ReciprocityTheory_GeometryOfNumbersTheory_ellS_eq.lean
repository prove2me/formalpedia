-- Prove2me | solution 1 for ReciprocityTheory.GeometryOfNumbersTheory.ellS_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:32:25.244225+00:00
-- url     : https://prove2.me/submissions/d9f20954-952f-4c64-bdf5-f6e76c107064

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
namespace ReciprocityTheory.GeometryOfNumbersTheory
theorem _root_.solution (h : HermFam K V) {r : ℕ} (v : Fin r → V) (R : ℝ) :
    ellS h v R = psi K r ⁻¹' ((Set.pi univ fun w => {u | qR (gramR h v w) u ≤ R ^ 2}) ×ˢ
      (Set.pi univ fun w : {w : InfinitePlace K // w.IsComplex} =>
        {u | qC (h.gram w.1.embedding v) u ≤ R ^ 2})) := by
  ext y
  simp [ellS, psi, Set.mem_pi]
end ReciprocityTheory.GeometryOfNumbersTheory
