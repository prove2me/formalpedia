-- Prove2me | solution 1 for GlobalTheory.WeightOrderLemmas.ideal_shift_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:23:36.800641+00:00
-- url     : https://prove2.me/submissions/9e33fb2d-e6ca-4ce3-b9f5-ae8aa72a0242

import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_WeightVariableFormula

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
open GlobalTheory GlobalTheory.WeightOrderLemmas
open MvPolynomial
open scoped MonomialOrder
open Formalism.GradedWeylDivisibility GlobalTheory.FrameRead Formalism.L2.DIV
open scoped Matrix
variable {Ix : Type} [Fintype Ix] [DecidableEq Ix] {p q n : ℕ} (h : p + q ≤ n) {K : Type} [Field K]
namespace GlobalTheory.WeightOrderLemmas
theorem _root_.solution {ρ ρ' : Row Ix p q} {c : K}
    (hq : ∀ i, shift ρ ρ' c (qf xl yl K i) ∈ II Ix p q n K) {P : MvPolynomial (Lt Ix p q n) K}
    (hP : P ∈ II Ix p q n K) : shift ρ ρ' c P ∈ II Ix p q n K := by
  obtain ⟨d, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.1 hP
  rw [map_sum]
  exact Ideal.sum_mem _ fun i _ => by rw [map_mul]; exact Ideal.mul_mem_left _ _ (hq i)
end GlobalTheory.WeightOrderLemmas
