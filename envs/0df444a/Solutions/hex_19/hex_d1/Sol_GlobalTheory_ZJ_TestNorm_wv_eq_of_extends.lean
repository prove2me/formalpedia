-- Prove2me | solution 1 for GlobalTheory.ZJ.TestNorm.wv_eq_of_extends
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:44:15.930972+00:00
-- url     : https://prove2.me/submissions/b453b31b-d3fb-4f32-86f4-05f175bbe1dc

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
import Theorems.hex_51.hex_3a.Thm_GlobalTheory_ZJ_TestNorm_wg_trans
import Theorems.hex_0d.hex_b0.Thm_GlobalTheory_ZJ_TestNorm_gen_mem
import Theorems.hex_5b.hex_d0.Thm_GlobalTheory_ZJ_TestNorm_un_eq_of_fine_charts
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_4c.hex_77.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_pull
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
variable {H HK A : Scheme.{0}} {M : LB H} {L : LB A} {j : HK ⟶ H} {φ : HK ⟶ A}
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {K : Type} [Field K]
  [Algebra V K] [IsFractionRing V K]
namespace GlobalTheory.ZJ.TestNorm
theorem _root_.solution (hM : M.IsLB) (hL : L.IsLB) {w : LB.Iso (L.pull φ) (M.pull j)} (hw : w.IsGen)
    {f : H ⟶ Sp V} [Smooth f] [GeometricallyIntegral f] {fK : HK ⟶ Sp K}
    (hK : IsPullback j fK f (spMap (algebraMap V K))) (e : Sp V ⟶ H) (he : e ≫ f = 𝟙 _) (ψ : H ⟶ A)
    (hψ : j ≫ ψ = φ) {c c' : Sp (OO p) ⟶ H} {q q' : Sp (PadicAlgCl p) ⟶ HK} (hc : q ≫ j = gPt p ≫ c)
    (hc' : q' ≫ j = gPt p ≫ c') (h : c ≫ f = c' ≫ f) {a a' : M.ι} {b b' : L.ι} (ha : c (cPt p) ∈ M.U a)
    (ha' : c' (cPt p) ∈ M.U a') (hb : (c ≫ ψ) (cPt p) ∈ L.U b) (hb' : (c' ≫ ψ) (cPt p) ∈ L.U b') :
    wv w q a b = wv w q' a' b' := by
  subst hψ
  have m : ∀ {c : Sp (OO p) ⟶ H} {q : Sp (PadicAlgCl p) ⟶ HK}, q ≫ j = gPt p ≫ c → ∀ {a b},
      c (cPt p) ∈ M.U a → (c ≫ ψ) (cPt p) ∈ L.U b →
      q (z₀ p) ∈ (M.pull j).U (fun _ => a) ⊓ (L.pull (j ≫ ψ)).U (fun _ => b) := fun {c q} hc {a b} ha hb => by
    have : (q ≫ j) (z₀ p) ∈ M.U a ⊓ ψ ⁻¹ᵁ L.U b := by
      rw [hc]
      exact gen_mem c ⟨ha, hb⟩
    exact ⟨mem_pull.2 this.1, mem_pull.2 this.2⟩
  refine un_eq_of_fine_charts hK e he (α := M.ι × L.ι) (κ := PUnit) (fun s => M.U s.1 ⊓ ψ ⁻¹ᵁ L.U s.2)
    (fun s t => res (inf_le_inf inf_le_left inf_le_left) (M.g s.1 t.1) *
      (res (inf_le_inf inf_le_right inf_le_right : _ ≤ ψ ⁻¹ᵁ L.U s.2 ⊓ ψ ⁻¹ᵁ L.U t.2)
        (pullU ψ (L.U s.2 ⊓ L.U t.2) (L.g s.2 t.2)))⁻¹)
    (fun s _ => (M.pull j).U (fun _ => s.1) ⊓ (L.pull (j ≫ ψ)).U (fun _ => s.2))
    (fun s _ => w.s (fun _ => s.1, fun _ => s.2)) (fun x => ?_) (fun s x => ?_) (fun s _ t _ x hs ht => ?_)
    hc hc' h (a := (a, b)) (a' := (a', b')) (b := ⟨⟩) (b' := ⟨⟩) ⟨ha, hb⟩ ⟨ha', hb'⟩ (m hc ha hb) (m hc' ha' hb')
  · obtain ⟨a, ha⟩ := exists_chart hM x
    obtain ⟨b, hb⟩ := exists_chart hL (ψ x)
    exact ⟨(a, b), ha, hb⟩
  · exact ⟨fun h => ⟨⟨⟩, mem_pull.2 h.1, mem_pull.2 h.2⟩, fun ⟨_, h⟩ => ⟨mem_pull.1 h.1, mem_pull.1 h.2⟩⟩
  · have hm : j x ∈ M.U s.1 ⊓ ψ ⁻¹ᵁ L.U s.2 ⊓ (M.U t.1 ⊓ ψ ⁻¹ᵁ L.U t.2) :=
      ⟨⟨mem_pull.1 hs.1, mem_pull.1 hs.2⟩, mem_pull.1 ht.1, mem_pull.1 ht.2⟩
    refine (wg_trans hw (𝟙 HK) x hm.1.1 hm.2.1 hm.1.2 hm.2.2).trans (congrArg (· * _) ?_)
    rw [Category.id_comp, Category.id_comp]
    exact ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res j x _ hm _) ((map_inv _ _).trans (congrArg (·⁻¹)
      ((gm_res j x _ hm _).trans (gm_pull j ψ x (L.U s.2 ⊓ L.U t.2) ⟨hm.1.2, hm.2.2⟩ _)))))).symm
end GlobalTheory.ZJ.TestNorm
