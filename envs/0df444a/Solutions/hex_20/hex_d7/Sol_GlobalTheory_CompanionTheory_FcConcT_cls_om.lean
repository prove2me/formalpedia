-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FcConcT.cls_om
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:32:37.619236+00:00
-- url     : https://prove2.me/submissions/4bbee6e6-000f-4cba-b0e8-62a80d3679f1

import Mathlib
import Definitions.hex_65.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosureOperatorFacts
import Definitions.hex_b0.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConcentrationTimeBound
import Theorems.hex_1c.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sub__e489f671e8cf
import Theorems.hex_d6.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_FcConcT_cls_sum__c6050099ed8b
import Theorems.hex_42.hex_66.Thm_GlobalTheory_CompanionTheory_FcCls_cls_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate InnerProductSpace ZeroAtInfty
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FcConcT
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Fc
open GlobalTheory.CompanionTheory.FcCls
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} [MeasurableSpace (G n)] [BorelSpace (G n)] {μ : Measure (G n)} [μ.IsHaarMeasure]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
namespace GlobalTheory.CompanionTheory.FcConcT
theorem _root_.solution (hOm : OmFormula) {f : Mat n → V} (hf : Sob μ f) :
    cls μ (Om f) = ∑ a, ∑ c, (cls μ (Rw (pw true a c) f) - cls μ (Rw (pw false a c) f)) := by
  have e : cls μ (Om f) = cls μ (fun g => ∑ a, ∑ c,
      (Rw (pw true a c) f g - Rw (pw false a c) f g)) :=
    cls_congr μ (fun g hg => hOm n V f hf.1 g hg)
  have hs : ∀ a c, MemLp (fun y : G n => Rw (pw true a c) f y.val - Rw (pw false a c) f y.val) 2 μ :=
    fun a c => (hf.2 _).sub (hf.2 _)
  rw [e, cls_sum' Finset.univ (fun a g => ∑ c, (Rw (pw true a c) f g - Rw (pw false a c) f g))
    (fun a _ => memLp_finset_sum _ fun c _ => hs a c)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [cls_sum' Finset.univ (fun c g => Rw (pw true a c) f g - Rw (pw false a c) f g)
    (fun c _ => hs a c)]
  exact Finset.sum_congr rfl fun c _ => cls_sub' (hf.2 _) (hf.2 _)
end GlobalTheory.CompanionTheory.FcConcT
