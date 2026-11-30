-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SliceLevelSetSmooth_sheet_eq_40d627fef276
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:52:03.313984+00:00
-- url     : https://prove2.me/submissions/ebe488ca-5b92-4eec-8985-4703ac25ac0d

import Mathlib
import Definitions.hex_f6.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceLevelSetSmooth
import Definitions.hex_47.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StStokesOnChart
import Definitions.hex_a3.hex_fe.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StLogNormGradDensNonneg
import Definitions.hex_04.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StMaDensChain
import Definitions.hex_85.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StChartMassCompact
import Definitions.hex_0c.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StSliceMassFinite
import Definitions.hex_75.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceIdeal
import Definitions.hex_71.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceSectionMass
import Definitions.hex_1b.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PChartMassCompact
import Definitions.hex_19.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffBoundaryBound
import Definitions.hex_46.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceCutChain
import Definitions.hex_91.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffDominated
import Definitions.hex_c4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PCutOffGradient
import Definitions.hex_b5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StokesOffDiscriminantWindow
import Definitions.hex_70.hex_64.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_LogIntegrableOnOfLogIntegrable
import Definitions.hex_c5.hex_32.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_SliceCut
import Definitions.hex_d0.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSliceLevelSetSmooth
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_54.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_StokesOffDiscriminant_contDiffAt_comp_sheet_2341a309fa24
import Theorems.hex_c3.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_vecCons_comp_613af14c7f72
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
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets ReciprocityTheory.AnForm ReciprocityTheory.AnForm.A
open scoped ContDiff
noncomputable section
open GroundTheory.Heights₂.Heights.SliceLevelSetSmooth
variable {ψ : ℝ → ℝ}
variable {n e : ℕ} {I : Ideal (MvPolynomial (Fin n) ℂ)} {A : Matrix (Fin (e + 1)) (Fin n) ℂ}
namespace GroundTheory.Heights₂.Heights.SliceLevelSetSmooth
theorem _root_.solution (hchain : MaDensChain.Statement) {F : ℝ → ℝ} (hF : ContDiff ℝ 2 F) (L : (Fin n → ℂ) → ℝ)
    (hL : SmoothNear (zeroSet I) L) {x : Fin n → ℂ} {y : Fin (e + 1) → ℂ}
    {s : (Fin (e + 1) → ℂ) → Fin n → ℂ} (hx : x ∈ fibre I A y) (hs : IsSheetAt I A x s) :
    maDens (fun k => (vecCons (F ∘ L) fun _ => L : Fin (e + 1) → (Fin n → ℂ) → ℝ) k ∘ s) y =
      deriv F (L x) * maDens (fun k => (fun _ => L : Fin (e + 1) → (Fin n → ℂ) → ℝ) k ∘ s) y +
        deriv (deriv F) (L x) * gradDens (fun _ : Fin e => L ∘ s) (L ∘ s) (L ∘ s) y := by
  obtain ⟨-, rfl⟩ := hx
  have hsx : s (A *ᵥ x) = x := hs.choose_spec.2.2.2.1
  have hG : ContDiffAt ℝ 2 (L ∘ s) (A *ᵥ x) := StokesOffDiscriminant.contDiffAt_comp_sheet hL hs
  have hcons : (fun k => (fun _ => L : Fin (e + 1) → (Fin n → ℂ) → ℝ) k ∘ s) =
      Fin.cons (L ∘ s) (fun _ : Fin e => L ∘ s) := by
    funext k
    exact Fin.cases rfl (fun _ => rfl) k
  have hch := (hchain e (fun _ => L ∘ s) F (L ∘ s) (A *ᵥ x) hF hG).1
  have hLx : (L ∘ s) (A *ᵥ x) = L x := by simp [hsx]
  rw [hLx] at hch
  rw [vecCons_comp, hcons]
  exact hch
end GroundTheory.Heights₂.Heights.SliceLevelSetSmooth
