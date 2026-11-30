-- Prove2me | solution 1 for PositivityTheory.KB.WhittakerCocycle.pCoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:41:17.829729+00:00
-- url     : https://prove2.me/submissions/a336c3bd-5585-42a8-8083-e659ccd268c7

import Definitions.hex_bb.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_Smooth
import Definitions.hex_f5.hex_5b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_WhittakerSmoothForms_ExtDerivDelG
import Theorems.hex_f8.hex_65.Thm_PositivityTheory_KB_WhittakerCocycle_extDeriv_delG
import Theorems.hex_a5.hex_37.Thm_PositivityTheory_KB_WhittakerCocycle_eta_zero
import Theorems.hex_39.hex_97.Thm_PositivityTheory_KB_WhittakerCocycle_skip_succAbove


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Set Filter Topology
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.WhittakerCocycle
set_option linter.unusedSectionVars false
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {Γ : Type} [Group Γ]
variable (U : Set V) (A : Γ →* (V →L[ℝ] V)) (φ : V → ℝ)
namespace PositivityTheory.KB.WhittakerCocycle
theorem _root_.solution (hH : PHom U A φ) (hS : PSmooth U A φ) (hC : PClosed U A φ) :
    PCoc U A φ := by
  intro H k c hc j
  induction j with
  | zero =>
    intro _ σ h _
    ext v
    simp only [delG, Finset.sum_apply, Pi.smul_apply, eta_zero, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.constOfIsEmpty_apply,
      ContinuousAlternatingMap.coe_zero, Pi.zero_apply, smul_eq_mul, Nat.sub_zero]
    rw [Finset.sum_range]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (hc.coc fun l => σ l)
    congr 2
    funext l
    exact skip_succAbove σ i l
  | succ j ih =>
    intro hj σ h hh
    have hj' : j ≤ k + 1 := by omega
    have e1 : k + 1 - (j + 1) = k - j := by omega
    rw [e1]
    have e2 : delG (k - j) (eta A φ c (j + 1)) σ h =
        delG (k - j) (fun τ => extDeriv (Kf A φ (eta A φ c j) τ)) σ h := rfl
    rw [e2, extDeriv_delG (k - j) (Kf A φ (eta A φ c j)) σ h (fun i =>
      ((hS H k c j _).2.contDiffAt (H.isOpen.mem_nhds hh)).differentiableAt (by simp))]
    have hev : delG (k - j) (Kf A φ (eta A φ c j)) σ =ᶠ[𝓝 h] eta A φ c j σ := by
      filter_upwards [H.isOpen.mem_nhds hh] with x hx
      rw [hH H j (k - j) (eta A φ c j) σ x hx]
      have h0 : Kf A φ (delG (k - j + 1) (eta A φ c j)) σ x = 0 := by
        unfold Kf
        have e3 : k - j + 1 = k + 1 - j := by omega
        simp only [e3, ih hj' _ x hx, smul_zero, finsum_zero]
      rw [h0, sub_zero]
    rw [hev.extDeriv_eq]
    exact hC H k c j σ h hh
end PositivityTheory.KB.WhittakerCocycle
