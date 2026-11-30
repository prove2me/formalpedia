-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.EisT.slash_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:32:09.566681+00:00
-- url     : https://prove2.me/submissions/25918406-ca3e-45d6-8a6d-7661590af531

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_f0.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorsOnHalfPlaneFunctionsAgreeExplicit
import Definitions.hex_56.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeTOperatorExplicitModularFormStatement
import Definitions.hex_25.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoSlashValueAtInfty
import Theorems.hex_57.hex_90.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_decomp_of_congr
import Theorems.hex_a7.hex_7c.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_toGL_mul
import Theorems.hex_25.hex_62.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_toGL_mat
import Theorems.hex_f5.hex_ec.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_gamma_le_lev
import Theorems.hex_bb.hex_99.Thm_GlobalTheory_HeckeFamilyMatrices_EisT_slash_lev
import Theorems.hex_31.hex_33.Thm_GlobalTheory_SlashUpperTriangularMatrices_toGL_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane Filter Topology
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.EisT
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped Pointwise
namespace GlobalTheory.HeckeFamilyMatrices.EisT
theorem _root_.solution (N l : ℕ) (k : ℤ) (q : ℕ) (hq : q.Prime) (hM : 0 < N * l)
    (hqM : ((N * l : ℕ) : ℤ) ∣ (q : ℤ) - 1)
    (f : ModularForm (Lev N l) k) (δ : Matrix (Fin 2) (Fin 2) ℤ) (u : SL(2, ℤ)) (hu : u ∈ Lev N l)
    (hdet : δ.det = q) (hδ : ∀ i j, ((N * l : ℕ) : ℤ) ∣ δ i j - mat u i j) (γ : SL(2, ℤ)) :
    ∃ b : ℤ, (⇑f ∣[k] toGL δ) ∣[k] γ = (⇑f ∣[k] γ) ∣[k] toGL (if (q : ℤ) ∣ (δ * mat γ) 0 0 ∧
      (q : ℤ) ∣ (δ * mat γ) 1 0 then !![(q : ℤ), b; 0, 1] else !![1, b; 0, (q : ℤ)]) := by
  obtain ⟨e, he, b, hA⟩ := decomp_of_congr (N * l) q (u * γ) (δ * mat γ) hM hq hqM
    (by simp [Matrix.det_mul, hdet, mat]) (by
      intro i j
      have h0 : δ * mat γ - mat (u * γ) = (δ - mat u) * mat γ := by
        simp [mat, Matrix.sub_mul]
      have h1 := congrFun (congrFun h0 i) j
      rw [Matrix.sub_apply] at h1
      rw [h1, Matrix.mul_apply, Fin.sum_univ_two]
      exact dvd_add (dvd_mul_of_dvd_left (by simpa using hδ i 0) _)
        (dvd_mul_of_dvd_left (by simpa using hδ i 1) _))
  refine ⟨b, ?_⟩
  set β := (if (q : ℤ) ∣ (δ * mat γ) 0 0 ∧ (q : ℤ) ∣ (δ * mat γ) 1 0 then !![(q : ℤ), b; 0, 1]
    else !![1, b; 0, (q : ℤ)]) with hβ
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hβdet : β.det ≠ 0 := by
    rw [hβ]; split_ifs <;> simp [Matrix.det_fin_two_of, hq.ne_zero]
  have hδdet : δ.det ≠ 0 := by rw [hdet]; exact hq0
  have hSL : ∀ g : SL(2, ℤ), (mat g).det ≠ 0 := fun g => by simp [mat]
  have key : toGL δ * (γ : GL (Fin 2) ℝ) = ((u * γ * e : SL(2, ℤ)) : GL (Fin 2) ℝ) * toGL β := by
    rw [← toGL_mat γ, ← toGL_mul _ _ hδdet (hSL γ), hA, ← toGL_mat, ← toGL_mul _ _ (hSL _) hβdet]
    congr 2
  have hc : γ * e * γ⁻¹ ∈ Lev N l := gamma_le_lev N l ((Gamma_normal (N * l)).conj_mem e he γ)
  have h2 : (⇑f) ∣[k] (u * γ * e) = (⇑f) ∣[k] γ := by
    have : u * γ * e = u * (γ * e * γ⁻¹) * γ := by group
    rw [this, SlashAction.slash_mul, SlashAction.slash_mul, slash_lev N l k f u hu,
      slash_lev N l k f _ hc]
  rw [ModularForm.SL_slash, ← SlashAction.slash_mul, key, SlashAction.slash_mul, ← ModularForm.SL_slash, h2]
end GlobalTheory.HeckeFamilyMatrices.EisT
