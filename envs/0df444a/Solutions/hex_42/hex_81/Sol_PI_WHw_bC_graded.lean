-- Prove2me | solution 1 for PI.WHw.bC_graded
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T17:07:32.894058+00:00
-- url     : https://prove2.me/submissions/1db888de-19e6-46bd-b462-38f21ecf8f5c

import Definitions.hex_7a.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_ClosedEqNablaC
import Definitions.hex_b1.hex_61.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LGradedLemmas
import Definitions.hex_b5.hex_15.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LHwinLemmas
import Definitions.hex_2c.hex_89.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_ClosedEqNabla
import Definitions.hex_0d.hex_a8.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQRowDivAdj
import Definitions.hex_59.hex_4e.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LFocksLemmas
import Definitions.hex_be.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightIrreducible_BCRowGenMonomial
import Theorems.hex_b9.hex_3d.Thm_PI_WHw_bC_multi
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.REAL
noncomputable section
open PI PI.WHw
namespace PI.WHw
theorem _root_.solution {r n : ℕ} (M : Submodule ℂ (MvPolynomial (Fin r × Fin n) ℂ)) (hM : RowDivClosed M)
    (f : MvPolynomial (Fin r × Fin n) ℂ) (hf : f ∈ M) (μ : Fin r → ℕ) :
    weightedHomogeneousComponent (rowW r n) μ f ∈ M := by
  classical
  have hw : ∀ (m : Fin r × Fin n →₀ ℕ) (a : Fin r),
      (Finsupp.weight (rowW r n) m) a = Finsupp.weight (lgraded_wa a) m := by
    intro m a
    simp only [Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply, rowW, lgraded_wa, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : v.1 = a
    · simp [h]
    · simp [h, Ne.symm h]
  obtain ⟨h, hhM, hh⟩ := bC_multi M hM μ Finset.univ f hf
  have e : weightedHomogeneousComponent (rowW r n) μ f = h := by
    ext m
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, hh]
    have hiff : Finsupp.weight (rowW r n) m = μ ↔
        ∀ a ∈ Finset.univ, Finsupp.weight (lgraded_wa a) m = μ a := by
      constructor
      · intro e a _
        rw [← hw, e]
      · intro e
        funext a
        rw [hw]
        exact e a (Finset.mem_univ a)
    by_cases e1 : Finsupp.weight (rowW r n) m = μ
    · rw [if_pos e1, if_pos (hiff.mp e1)]
    · rw [if_neg e1, if_neg (fun h' => e1 (hiff.mpr h'))]
  rw [e]
  exact hhM
end PI.WHw
