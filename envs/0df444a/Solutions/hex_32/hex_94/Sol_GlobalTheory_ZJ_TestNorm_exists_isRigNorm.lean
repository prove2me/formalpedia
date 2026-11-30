-- Prove2me | solution 1 for GlobalTheory.ZJ.TestNorm.exists_isRigNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:43:46.13101+00:00
-- url     : https://prove2.me/submissions/5a653e31-0b3f-4e3f-aa94-2679268c0150

import Mathlib
import Definitions.hex_ac.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_Biextensions_CubicalExtendsSt
import Definitions.hex_1e.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsNormalSchemeSp
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_72.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsInverseExtensionProperClosure
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyThetaExtensionTest
import Definitions.hex_69.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnEqOfFineCharts
import Definitions.hex_c6.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsRigNorm
import Theorems.hex_e8.hex_5a.Thm_GlobalTheory_ZJ_TestNorm_wv_pos
import Theorems.hex_eb.hex_9c.Thm_GlobalTheory_ZJ_TestNorm_wv_trans
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_3f.hex_a2.Thm_GlobalTheory_ZJ_TestNorm_un_pos
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZJ
noncomputable section
open GlobalTheory GlobalTheory.ZJ GlobalTheory.ZJ.TestNorm
open CubeGen
variable {p : ℕ} [Fact p.Prime]
variable {C : Core} {T : C.Theta} {y : Sp (OO p) ⟶ C.Z} (τ : C.Test y)
variable {τ} {c c' : Sp (OO p) ⟶ τ.H.left} {q q' : Sp (PadicAlgCl p) ⟶ pullback τ.H.hom (Out.jK τ.V)}
variable (E : T.Ext τ)
namespace GlobalTheory.ZJ.TestNorm
theorem _root_.solution (hp : IsPullback τ.f τ.H.hom C.GG.hom τ.y₀) : ∃ ρ, 0 < ρ ∧ IsRigNorm E ρ := by
  by_cases h : ∃ c q, ∃ (u : Sp (PadicAlgCl p) ⟶ C.U.toScheme) (a : E.L.L.ι) (b : T.L.L.ι), IsLift τ c q ∧
    q ≫ τ.φ = u ≫ eSec C.A ∧ c (cPt p) ∈ E.L.L.U a ∧ (q ≫ τ.φ) (z₀ p) ∈ T.L.L.U b
  swap
  · exact ⟨1, one_pos, fun c q u a b h₁ h₂ h₃ h₄ => absurd ⟨c, q, u, a, b, h₁, h₂, h₃, h₄⟩ h⟩
  obtain ⟨c', q', u', a', b', k₁, k₂, k₃, k₄⟩ := h
  refine ⟨_, mul_pos (un_pos (gm u' (z₀ p) (LB.wchart T.L.L (fun _ : PUnit => eSec C.A) fun _ => b')
    (T.L.rig.s fun _ => b'))) (wv_pos E.w q' a' b'), fun c q u a b h₁ h₂ h₃ h₄ => ?_⟩
  have he : eSec C.A ≫ C.A.hom = 𝟙 _ := Over.w η[C.A]
  have base : ∀ {c q} {u : Sp (PadicAlgCl p) ⟶ C.U.toScheme}, IsLift τ c q → q ≫ τ.φ = u ≫ eSec C.A →
      u ≫ C.U.ι = gPt p ≫ y := fun {c q u} h₁ h₂ => by
    rw [← h₁.base, h₂, Category.assoc]
    exact congrArg (u ≫ ·) ((Category.id_comp _).symm.trans ((congrArg (· ≫ C.U.ι) he.symm).trans
      (Category.assoc _ _ _)))
  obtain rfl : u = u' := (cancel_mono C.U.ι).1 ((base h₁ h₂).trans (base k₁ k₂).symm)
  obtain ⟨rfl, rfl⟩ := h₁.unique hp k₁ (h₂.trans k₂.symm)
  have m : ∀ {b}, (q ≫ τ.φ) (z₀ p) ∈ T.L.L.U b →
      u (z₀ p) ∈ LB.wchart T.L.L (fun _ : PUnit => eSec C.A) fun _ => b := fun {b} hb =>
    Set.mem_iInter.2 fun _ => by rw [h₂] at hb; exact hb
  rw [gen_trans T.L.rigGen u _ (m h₄) (m k₄), trF, Fintype.prod_unique, zpow_one, map_mul, ← h₂,
    ← wv_trans E.w_gen h₁.2 h₃ k₃ h₄ k₄]
  ring
end GlobalTheory.ZJ.TestNorm
