-- Prove2me | solution 1 for GlobalTheory.ZJ.TestNorm.IsLift.theta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:29.874275+00:00
-- url     : https://prove2.me/submissions/f89ea5b1-b982-439b-ac1e-95580a58509a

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
import Theorems.hex_b6.hex_5b.Thm_GlobalTheory_SecPullIso_isUnit_gs_iff
import Theorems.hex_8d.hex_ee.Thm_GlobalTheory_ZJ_CubeGen_isUnit_gs_iff
import Theorems.hex_77.hex_fb.Thm_GlobalTheory_ZJ_CubeGen_mem_nonzeroLocus_iff
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_5a.hex_2b.Thm_GlobalTheory_ZJ_TestNorm_gs_comp
import Theorems.hex_19.hex_47.Thm_GlobalTheory_ZJ_TestNorm_sn_gs
import Theorems.hex_61.hex_30.Thm_GlobalTheory_ZJ_TestNorm_sn_integral
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull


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
namespace IsLift
theorem _root_.solution (h : IsLift τ c q) {a : E.L.L.ι} {b : T.L.L.ι} (ha : c (cPt p) ∈ E.L.L.U a)
    (hb : (q ≫ τ.φ) (z₀ p) ∈ T.L.L.U b) :
    ‖valF (q ≫ τ.φ) _ (T.θ.f b)‖ * wv E.w q a b ≤ 1 ∧
      (‖valF (q ≫ τ.φ) _ (T.θ.f b)‖ * wv E.w q a b = 1 ↔ c (cPt p) ∈ Out.nonzeroLocus E.θ) := by
  have ha' : jg τ (q (z₀ p)) ∈ E.L.L.U a := by
    show (q ≫ jg τ) _ ∈ _
    rw [h.2]
    exact gen_mem c ha
  have hm : q (z₀ p) ∈ (E.L.L.pull (jg τ)).U (fun _ => a) ⊓ (T.L.L.pull τ.φ).U (fun _ => b) :=
    ⟨mem_pull.2 ha', mem_pull.2 hb⟩
  have e := congrArg (q.stalkMap (z₀ p)).hom (E.θ_eq _ a b ha' hb)
  rw [map_mul, ← gs_comp q _ _ _ ha', ← gs_comp q _ _ _ hb, h.2] at e
  have e₁ := (gs_stalkMap q (z₀ p) _ hm (E.w.s (fun _ => a, fun _ => b)).val).symm.trans (gs_unit q _ _ hm _)
  have e₂ : ‖valF (q ≫ τ.φ) _ (T.θ.f b)‖ * wv E.w q a b = sn p (gs (gPt p ≫ c) (z₀ p) _ (E.θ.f a)) := by
    rw [e, map_mul, ← sn_gs _ hb, _root_.mul_comm]
    exact congrArg (· * _) (congrArg (sn p) e₁).symm
  rw [e₂, mem_nonzeroLocus_iff E.θ c _ ha, isUnit_gs_iff c _ _ ha]
  exact sn_integral c ha _
end IsLift
end GlobalTheory.ZJ.TestNorm
