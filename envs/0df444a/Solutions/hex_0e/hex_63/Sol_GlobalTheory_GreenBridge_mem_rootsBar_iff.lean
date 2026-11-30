-- Prove2me | solution 1 for GlobalTheory.GreenBridge.mem_rootsBar_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:53:55.16046+00:00
-- url     : https://prove2.me/submissions/f2c28c3f-02b6-461f-80af-8d37ac5188b6

import Mathlib
import Definitions.hex_13.hex_d4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GreenRegularCharacters_7e37b0d3a96055e0
import Definitions.hex_58.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspidalCharExistsOfGreen
import Definitions.hex_f3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FixedMemRange
import Definitions.hex_49.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SumRangeEqRoots

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GreenBridge
open Polynomial Formalism.CyclotomicNorms GlobalTheory.GLq
open scoped Classical
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.GreenBridge
theorem _root_.solution {P : (ZMod g)[X]} (hP : P ≠ 0) {x : Fbar g} : x ∈ rootsBar P ↔ aeval x P = 0 := by
  rw [rootsBar, mem_roots (Polynomial.map_ne_zero hP), IsRoot, eval_map, aeval_def]
end GlobalTheory.GreenBridge
