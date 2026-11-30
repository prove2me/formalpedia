-- Prove2me | solution 1 for GlobalTheory.WeylTensorSubst.subst_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:29:08.985254+00:00
-- url     : https://prove2.me/submissions/04d9a704-9398-4565-8edc-ccea894d8d3a

import Mathlib
import Definitions.hex_72.hex_70.Def_Formalism_UnipotentAdelicQuotients_WeylLatDual
import Definitions.hex_6e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolFunApply
import Definitions.hex_49.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeylRowActionMemWeylLatticeSquare
import Definitions.hex_4b.hex_e3.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LClosedeqLemmas
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_68.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeylLatticeDualInvariantUnit
import Theorems.hex_f4.hex_d7.Thm_GlobalTheory_WeylTensorSubst_expands_rowSubst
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
open GlobalTheory GlobalTheory.WeylTensorSubst
variable {p : ℕ} [Fact p.Prime] {N : ℕ}
variable {T : Type} [Fintype T]
namespace GlobalTheory.WeylTensorSubst
theorem _root_.solution {ν : T → Fin N → ℕ} (g : T → Matrix (Fin N) (Fin N) ℂ_[p]) (c : ℂ_[p]) (hc : ‖c‖ ≤ 1)
    (hg : ∀ τ a b, ‖g τ a b‖ ≤ 1) {F : (T → Matrix (Fin N) (Fin N) ℂ_[p]) → ℂ_[p]}
    (hF : F ∈ WeylLatticeDuality.DelW p T N ν) :
    (fun y => c * F (fun τ => g τ * y τ)) ∈ WeylLatticeDuality.DelW p T N ν := by
  induction hF using AddSubgroup.closure_induction with
  | mem F hF =>
    obtain ⟨r, f, hr, hf, rfl⟩ := hF
    choose m o h ho hh he using fun τ => expands_rowSubst (ν τ) (g τ) (hg τ) (hf τ)
    have hb : ∀ x : ∀ τ, Fin (m τ), ‖c * r * ∏ τ, o τ (x τ)‖ ≤ 1 := fun x => by
      rw [norm_mul, norm_mul, norm_prod]
      exact mul_le_one₀ (mul_le_one₀ hc (norm_nonneg _) hr) (Finset.prod_nonneg fun _ _ => norm_nonneg _)
        (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun τ _ => ho τ _)
    have hgen : ∀ x : ∀ τ, Fin (m τ), (fun y : T → Matrix (Fin N) (Fin N) ℂ_[p] => (c * r * ∏ τ, o τ (x τ)) *
        ∏ τ, eval (fun k : Fin N × Fin N => y τ k.1 k.2) (map (Int.castRingHom ℂ_[p]) (h τ (x τ)))) ∈
        WeylLatticeDuality.DelW p T N ν := fun x =>
      AddSubgroup.subset_closure ⟨c * r * ∏ τ, o τ (x τ), fun τ => h τ (x τ), hb x, fun τ => hh τ _, rfl⟩
    convert AddSubgroup.sum_mem _ (t := Finset.univ) (fun x _ => hgen x) using 1
    funext y
    rw [Finset.sum_apply]
    have e : ∀ τ, eval (fun k : Fin N × Fin N => (g τ * y τ) k.1 k.2) (map (Int.castRingHom ℂ_[p]) (f τ)) =
        ∑ j, o τ j * ev (h τ j) (y τ) := fun τ => congrFun (he τ) (y τ)
    simp only [e]
    classical
    rw [Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.prod_mul_distrib]
    simp only [ev]
    ring
  | zero =>
    convert zero_mem (WeylLatticeDuality.DelW p T N ν) using 1
    funext y; simp
  | add F G _ _ hF hG =>
    convert add_mem hF hG using 1
    funext y; simp [mul_add]
  | neg F _ hF =>
    convert neg_mem hF using 1
    funext y; simp
end GlobalTheory.WeylTensorSubst
