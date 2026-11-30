-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_maDens_cons_add_84e54e860de7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:08:31.875688+00:00
-- url     : https://prove2.me/submissions/faf06401-323d-468c-98db-1656e72a2570

import Mathlib
import Definitions.hex_b8.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StatementsGreenReg
import Definitions.hex_76.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceFormMass
import Definitions.hex_08.hex_ce.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSheetLogNormDens
import Definitions.hex_14.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_FsLogRegBasic
import Definitions.hex_23.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetSumMeasurable
import Definitions.hex_a6.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOff
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_8a.hex_bd.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_LintegralImageEqLintegralNormSqDetMul
import Definitions.hex_d4.hex_f3.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_MdiscSt
import Definitions.hex_06.hex_d9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterOsgood
import Definitions.hex_70.hex_d5.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFormIntPos
import Theorems.hex_ff.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_FormIntegralPositivity_analyticAt_sheet_3053da288b28
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_ec.hex_f5.Thm_ReciprocityTheory_AnForm_A_hessC_add
import Theorems.hex_88.hex_79.Thm_ReciprocityTheory_AnForm_A_mdisc_update_add
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.FormIntegralPositivity
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights.FormIntegralPositivity
theorem _root_.solution {d : ℕ} {J : Ideal (MvPolynomial (Fin n) ℂ)}
    {A : Matrix (Fin (d + 1)) (Fin n) ℂ} {x : Fin n → ℂ} {s : (Fin (d + 1) → ℂ) → Fin n → ℂ}
    (hs : IsSheetAt J A x s) (f g : (Fin n → ℂ) → ℝ) (φ : Fin d → (Fin n → ℂ) → ℝ)
    (hf : ContDiffAt ℝ 2 f x) (hg : ContDiffAt ℝ 2 g x) :
    maDens (fun k => vecCons (fun z => f z + g z) φ k ∘ s) (A *ᵥ x) =
      maDens (fun k => vecCons f φ k ∘ s) (A *ᵥ x) + maDens (fun k => vecCons g φ k ∘ s) (A *ᵥ x) := by
  have hsx : s (A *ᵥ x) = x := by
    obtain ⟨_, _, _, _, h, _⟩ := hs
    exact h
  have hS : ContDiffAt ℝ 2 s (A *ᵥ x) := (analyticAt_sheet hs).restrictScalars.contDiffAt
  have hf' : ContDiffAt ℝ 2 (f ∘ s) (A *ᵥ x) := (hsx ▸ hf).comp _ hS
  have hg' : ContDiffAt ℝ 2 (g ∘ s) (A *ᵥ x) := (hsx ▸ hg).comp _ hS
  have hadd : hessC ((fun z => f z + g z) ∘ s) (A *ᵥ x) =
      hessC (f ∘ s) (A *ᵥ x) + hessC (g ∘ s) (A *ᵥ x) :=
    ReciprocityTheory.AnForm.A.hessC_add (f ∘ s) (g ∘ s) _ hf' hg'
  have key : ∀ F : (Fin n → ℂ) → ℝ, (fun k => hessC (vecCons F φ k ∘ s) (A *ᵥ x)) =
      Function.update (fun k => hessC (vecCons f φ k ∘ s) (A *ᵥ x)) 0 (hessC (F ∘ s) (A *ᵥ x)) := by
    intro F
    funext k
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · simp
    · simp
  simp only [maDens]
  rw [key (fun z => f z + g z), key g, hadd, ReciprocityTheory.AnForm.A.mdisc_update_add, ← key f, Complex.add_re,
    mul_add]
end GroundTheory.Heights₂.Heights.FormIntegralPositivity
