-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.sheetDensity_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:39:58.562643+00:00
-- url     : https://prove2.me/submissions/987f93a1-1d1c-4a27-8835-78e096015f5a

import Mathlib
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_4a.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_MoriwakiSt
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_1c.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPieceDegree
import Definitions.hex_a9.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsEmbeddingPieces
import Definitions.hex_b9.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Statements
import Definitions.hex_b0.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPushDown
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_89.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PointsIntegralConjugationSymmetry
import Theorems.hex_6d.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_Giv_maDensity_comp_star
import Theorems.hex_10.hex_4e.Thm_GlobalTheory_CompanionTheory_Ar_Giv_star_mem_mcPts
import Theorems.hex_1c.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Giv_isSheet_star
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Topology NumberField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open MeasureTheory
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)]
variable {e : ℕ} {P : Ideal (MRing ι)}
  {Ψ Ψ' : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {L : Fin e → HermLine ι} (hLc : ∀ j, IsConjInvariantH (L j))
    {B B' : HermLine ι} (hBB : ∀ z ∈ mcPts P, B'.h (star z) = B.h z)
    (hΨ : ∀ w, Ψ' (star w) = star (Ψ w)) (hΨ' : ∀ w, Ψ (star w) = star (Ψ' w)) {y : Fin e → ℂ}
    (hy : ∀ w γ γ', IsSheet P Ψ y w γ → IsSheet P Ψ y w γ' →
      logNorm B 1 (γ y) * maDensity (fun j y' => pot L j (γ y')) y =
        logNorm B 1 (γ' y) * maDensity (fun j y' => pot L j (γ' y')) y)
    (w : ((k : K) → ι k) → ℂ) :
    sheetDensity P Ψ (pot L) (logNorm B 1) y w =
      sheetDensity P Ψ' (pot L) (logNorm B' 1) (star y) (star w) := by
  have back : ∀ γ, IsSheet P Ψ' (star y) (star w) γ →
      IsSheet P Ψ y w (fun y' => star (γ (star y'))) := fun γ h => by
    have := isSheet_star hΨ' h
    simpa only [star_star] using this
  unfold sheetDensity
  by_cases hex : ∃ γ, IsSheet P Ψ y w γ
  · have hex' : ∃ γ, IsSheet P Ψ' (star y) (star w) γ :=
      ⟨_, isSheet_star hΨ hex.choose_spec⟩
    rw [dif_pos hex, dif_pos hex', hy w _ _ hex.choose_spec (back _ hex'.choose_spec)]
    set γ := hex'.choose with hγ
    have hspec : IsSheet P Ψ' (star y) (star w) γ := hex'.choose_spec
    have hz : γ (star y) ∈ mcPts P := hspec.2.self_of_nhds.2.1
    have h1 : logNorm B 1 (star (γ (star (y)))) = logNorm B' 1 (γ (star y)) := by
      have h2 : B'.h (γ (star y)) = B.h (star (γ (star y))) := by
        have := hBB _ (star_mem_mcPts hz)
        rwa [star_star] at this
      simp [logNorm, h2]
    have h3 : maDensity (fun j y' => pot L j (star (γ (star y')))) y =
        maDensity (fun j y' => pot L j (γ y')) (star y) := by
      rw [← maDensity_comp_star]
      congr 1
      funext j y'
      simp only [pot]
      congr 1
      exact hLc j _
    rw [h1, h3]
  · have hex' : ¬ ∃ γ, IsSheet P Ψ' (star y) (star w) γ := fun ⟨γ, h⟩ => hex ⟨_, back γ h⟩
    rw [dif_neg hex, dif_neg hex']
end GlobalTheory.CompanionTheory.Ar.Giv
