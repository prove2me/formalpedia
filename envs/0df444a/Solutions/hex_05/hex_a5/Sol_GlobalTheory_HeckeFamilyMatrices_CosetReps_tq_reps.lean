-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CosetReps.tq_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:54:01.183149+00:00
-- url     : https://prove2.me/submissions/7b049b83-1780-4cd5-b642-663189cec18d

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_38.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeDoubleCosetRepsGammaOneGammaZeroLevel
import Theorems.hex_7f.hex_47.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_mat_slMk
import Theorems.hex_ef.hex_dd.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_dc_entries
import Theorems.hex_4b.hex_6e.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_exists_upper
import Theorems.hex_38.hex_da.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_upper_mem
import Theorems.hex_46.hex_26.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diam_case
import Theorems.hex_54.hex_de.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_tqFam_lt
import Theorems.hex_a9.hex_29.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_tqFam_ge
import Theorems.hex_1c.hex_38.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_tq_inj
import Theorems.hex_63.hex_54.Thm_GlobalTheory_HeckeFamilyMatrices_CosetReps_diag_mem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HeckeFamilyMatrices.CosetReps.mat_slMk

set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CosetReps
open Matrix
namespace GlobalTheory.HeckeFamilyMatrices.CosetReps
theorem _root_.solution {N l q : ℕ} (hq : q.Prime) (hqNl : ¬ q ∣ N * l) (σ : SL(2, ℤ))
    (hσ : IsDiam N l (q : ZMod N) σ) : IsDCReps (Lev N l) (dg 1 q) (tqFam q σ) := by
  have := Fact.mk hq
  have hqN : IsUnit (q : ZMod N) := (ZMod.isUnit_iff_coprime q N).2
    ((Nat.Prime.coprime_iff_not_dvd hq).2 fun h => hqNl (dvd_mul_of_dvd_left h l))
  have hql : IsUnit (q : ZMod l) := (ZMod.isUnit_iff_coprime q l).2
    ((Nat.Prime.coprime_iff_not_dvd hq).2 fun h => hqNl (dvd_mul_of_dvd_right h N))
  refine ⟨fun i => ?_, fun γ₁ γ₂ => ?_⟩
  · by_cases hi : (i : ℕ) < q
    · rw [tqFam_lt σ i hi]
      exact upper_mem N l q i
    · rw [tqFam_ge σ i hi]
      exact diag_mem hq hqNl hqN σ hσ
  · obtain ⟨hdet, ha, hc, hcl⟩ := dc_entries q γ₁ γ₂ γ₁.2 γ₂.2
    have key : ∃ i, ∃ γ : Lev N l, mat γ₁ * dg 1 q * mat γ₂ = mat γ * tqFam q σ i := by
      by_cases hnd : (((mat γ₁ * dg 1 q * mat γ₂) 0 0 : ℤ) : ZMod q) = 0 ∧
          (((mat γ₁ * dg 1 q * mat γ₂) 1 0 : ℤ) : ZMod q) = 0
      · obtain ⟨γ, hγ, hM⟩ := diam_case hq.ne_zero hqN hql σ hσ _ hdet ha hc hcl
          ((CharP.intCast_eq_zero_iff (ZMod q) q _).1 hnd.1) ((CharP.intCast_eq_zero_iff (ZMod q) q _).1 hnd.2)
        exact ⟨Fin.last q, ⟨γ, hγ⟩, by rw [tqFam_ge σ _ (by simp)]; exact hM⟩
      · obtain ⟨j, hj, γ, hγ, hM⟩ := exists_upper hq hqN _ hdet ha hc hcl hnd
        exact ⟨⟨j, by omega⟩, ⟨γ, hγ⟩, by rw [tqFam_lt σ _ hj]; exact hM⟩
    obtain ⟨i, γ, hγ⟩ := key
    exact ⟨i, ⟨γ, hγ⟩, fun i' ⟨γ', hγ'⟩ => tq_inj hq σ γ' γ i' i (hγ'.symm.trans hγ)⟩
end GlobalTheory.HeckeFamilyMatrices.CosetReps
