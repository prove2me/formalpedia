-- Prove2me | solution 1 for Formalism.CohomologicalDescent.LR.dual_int_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T04:55:03.987307+00:00
-- url     : https://prove2.me/submissions/2cbf26a6-a4e4-4eb5-8b52-3e1d8d07621c

import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_0a.hex_ee.Def_Formalism_GradedWeylDivisibility_StatementE
import Definitions.hex_0f.hex_60.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQHW
import Definitions.hex_36.hex_35.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_FockQWordAdj
import Definitions.hex_99.hex_63.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LrcFockZeroRight
import Theorems.hex_08.hex_75.Thm_Formalism_CohomologicalDescent_LR_lrc_intQ_apply
import Theorems.hex_3b.hex_bf.Thm_Formalism_CohomologicalDescent_LR_lrc_den_dvd_mul
import Theorems.hex_e2.hex_f5.Thm_Formalism_GradedWeylDivisibility_dualWeylIntRat
import Theorems.hex_2f.hex_ad.Thm_Formalism_GradedWeylDivisibility_lccomp_weight_colW_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility
namespace Formalism.CohomologicalDescent.LR
theorem _root_.solution (hC : CoeffWord) (hL : LowerTriIntegral) (l : ℕ) (hl : l.Prime) (r : ℕ) (ν : Fin r → ℕ)
    (g : MvPolynomial (Fin r × Fin r) ℚ) (hg : g ∈ dualWeyl ℚ r r ν)
    (h : ∀ ω : List (Fin r × Fin r × ℕ), eval (idFrame ℚ r r) (applyWord ℚ ω g) ∈ Zl l) :
    ∃ m : ℤ, ¬ (l : ℤ) ∣ m ∧ ∃ g' ∈ dualWeyl ℤ r r ν, (m : ℚ) • g = intQ r r g' := by
  classical
  have hhom : IsWeightedHomogeneous (colW r r) g ν := hg.1
  have h1 : ∀ e : Fin r × Fin r →₀ ℕ, LowerTri e → coeff e g ∈ Zl l := by
    intro e he
    by_cases hs : ∀ s : Fin r, ∑ a : Fin r, e (a, s) = ν s
    · rw [hC ℚ r r ν g e hhom he hs]
      exact h _
    · have : coeff e g = 0 := by
        by_contra hne
        apply hs
        intro s
        rw [← lccomp_weight_colW_apply, hhom hne]
      rw [this]
      exact (Zl l).zero_mem
  set M : ℕ := ∏ e ∈ g.support.filter (fun e => LowerTri e), (coeff e g).den with hM
  have hMc : M.Coprime l := by
    rw [hM]
    refine Nat.Coprime.prod_left fun e he => ?_
    exact h1 e (Finset.mem_filter.1 he).2
  have h2 : ∀ e : Fin r × Fin r →₀ ℕ, LowerTri e → ∃ z : ℤ, coeff e ((M : ℚ) • g) = z := by
    intro e he
    rw [coeff_smul, smul_eq_mul]
    by_cases hes : e ∈ g.support
    · exact lrc_den_dvd_mul _ _ (Finset.dvd_prod_of_mem (fun e => (coeff e g).den) (Finset.mem_filter.2 ⟨hes, he⟩))
    · rw [notMem_support_iff.1 hes]
      exact ⟨0, by simp⟩
  have hMg : (M : ℚ) • g ∈ dualWeyl ℚ r r ν := (dualWeyl ℚ r r ν).smul_mem _ hg
  obtain ⟨Q', hQ'⟩ := hL r r ν _ hMg h2
  refine ⟨(M : ℤ), (lrc_coprime_iff hl M).1 hMc, Q', ?_, ?_⟩
  · rw [dualWeylIntRat r r ν Q', ← lrc_intQ_apply, ← hQ']
    exact hMg
  · rw [← hQ']
    push_cast
    rfl
end Formalism.CohomologicalDescent.LR
