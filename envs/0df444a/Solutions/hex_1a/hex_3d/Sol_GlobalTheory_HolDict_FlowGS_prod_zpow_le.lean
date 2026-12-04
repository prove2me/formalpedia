-- Prove2me | solution 1 for GlobalTheory.HolDict.FlowGS.prod_zpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T07:12:57.66814+00:00
-- url     : https://prove2.me/submissions/d58cb7c0-8ff7-48e6-bf62-b56636e97348

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_5a.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PartialNonneg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HolDict GlobalTheory.HolDict.FlowGS
namespace GlobalTheory.HolDict.FlowGS
theorem _root_.solution {n : ℕ} (v : Fin n → ℂ) (w : Fin n → ℤ) (M : ℝ) (h : ∀ a, ‖v a‖ ≤ M ∧ ‖v a‖⁻¹ ≤ M) :
    ‖∏ a, v a ^ w a‖ ≤ M ^ (∑ a, (w a).natAbs) := by
  rw [norm_prod, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod (fun a _ => norm_nonneg _)
  intro a _
  obtain ⟨h1, h2⟩ := h a
  rw [norm_zpow]
  rcases Int.natAbs_eq (w a) with hw | hw
  · conv_lhs => rw [hw]
    rw [zpow_natCast]
    exact pow_le_pow_left₀ (norm_nonneg _) h1 _
  · conv_lhs => rw [hw]
    rw [_root_.zpow_neg, zpow_natCast, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) h2 _
end GlobalTheory.HolDict.FlowGS
