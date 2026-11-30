-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.eq_zero_of_setIntegral_fundamentalDomain_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:22:36.887863+00:00
-- url     : https://prove2.me/submissions/af6c0b1f-f2b4-4aee-a6a2-1edd4d0259b5

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_e5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfSetIntegralFundamentalDomainEqZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
namespace GlobalTheory.TorsionForm.FlatAcyc
theorem _root_.solution :
    ∀ {g : ℕ} (M : Submodule ℤ (Fl g)) (D : Set (Fl g)), IsLat M → MeasurableSet D →
      IsAddFundamentalDomain M.toAddSubgroup D volume → ∀ q : Fl g → ℝ, Continuous q →
      (∀ x, 0 ≤ q x) → (∀ l ∈ M, ∀ x, q (x + l) = q x) → IntegrableOn q D →
      ∫ x in D, q x = 0 → ∀ x, q x = 0 := by
  intro g M D hM hD hF q hq h0 hper hint hz
  obtain ⟨hdisc, _⟩ := hM
  haveI : Countable M := inferInstance
  haveI : Countable M.toAddSubgroup := this
  have h1 : q =ᵐ[volume.restrict D] 0 :=
    (setIntegral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall h0) hint).1 hz
  have h2 : volume ({x | q x ≠ 0} ∩ D) = 0 := by
    rw [← Measure.restrict_apply' hD]
    exact h1
  have h3 : volume {x | q x ≠ 0} = 0 := by
    refine hF.measure_zero_of_invariant _ (fun l => ?_) h2
    ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    have := hper _ (M.neg_mem l.2) x
    show q ((-(l : Fl g)) + x) ≠ 0 ↔ q x ≠ 0
    rw [add_comm, this]
  have h4 : q =ᵐ[volume] fun _ => 0 := h3
  have := (hq.ae_eq_iff_eq volume continuous_const).1 h4
  exact fun x => congrFun this x
end GlobalTheory.TorsionForm.FlatAcyc
