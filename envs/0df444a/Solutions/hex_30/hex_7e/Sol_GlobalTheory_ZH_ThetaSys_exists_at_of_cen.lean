-- Prove2me | solution 1 for GlobalTheory.ZH.ThetaSys.exists_at_of_cen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:44:47.598332+00:00
-- url     : https://prove2.me/submissions/785c3f09-1bb0-4e4a-81f3-36ae2fec6524

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_e8.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_OrthogonalFreeOfPerfectAltZmod
import Definitions.hex_09.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_NormNatCastPadicAlgClOfCoprime
import Theorems.hex_5b.hex_70.Thm_GlobalTheory_ZH_RatModel_Cen_norm_val_le_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_ef.hex_b5.Thm_GlobalTheory_ZH_RatModel_norm_val_le_one
import Theorems.hex_66.hex_c3.Thm_GlobalTheory_ZH_RatModel_range_eq_singleton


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
noncomputable section
open GlobalTheory GlobalTheory.ZH
open Classical
open GlobalTheory.ZH.ThetaSys
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (S : ThetaSys o Ω)
namespace GlobalTheory.ZH.ThetaSys
theorem _root_.solution (M : RatModel o Ω) {U₀ : M.Z.Opens} (hle : S.R ≤ M.ringOn U₀) {z : M.Z} {p : ℕ} [Fact p.Prime]
    {y : Sp (OO p) ⟶ M.Z} (hc : M.Cen U₀ z y) :
    ∃ y₀ : S.R →+* PadicAlgCl p, S.At M y y₀ ∧ ∀ a : o, ‖y₀ (algebraMap o S.R a)‖ ≤ 1 := by
  have hw : S.R ≤ M.O ((gPt p ≫ y) (IsLocalRing.closedPoint _)) :=
    fun x hx => RatModel.mem_ringOn.1 (hle hx) _ (hc.2 ⟨_, rfl⟩)
  exact ⟨(RatModel.valHom (gPt p ≫ y) _ (RatModel.range_eq_singleton _ _)).comp (Subalgebra.inclusion hw).toRingHom,
    fun _ => rfl, fun a => hc.norm_val_le_one ((M.O z).algebraMap_mem a)⟩
end GlobalTheory.ZH.ThetaSys
