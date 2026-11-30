-- Prove2me | solution 1 for GlobalTheory.ProjSpace.toProj_eq_comp_of_locally
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:35:11.003833+00:00
-- url     : https://prove2.me/submissions/2ad2a15b-55f4-48d5-9bb3-b30b027c167c

import Mathlib
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_ProjSpace_resG_appLE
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
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus PolAV RelAmple VeryAmpleAt powOver)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG LBIso IsProjOver)
open ReciprocityTheory.ChartRestriction.G.DVR.SecOps (secScale)
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjSpace
variable {R : Type} [CommRing R] {M : ℕ} {Y Z : Scheme.{0}} {L L' : LB Y}
variable {f : Y ⟶ Sp R} {s : Fin (M + 1) → L.Sec} (hs : ⨆ i, nonzeroLocus (s i) = ⊤)
namespace GlobalTheory.ProjSpace
theorem _root_.solution (g : Z ⟶ Y) {B : LB Z} {t : Fin (M + 1) → B.Sec}
    (ht : ⨆ i, nonzeroLocus (t i) = ⊤)
    (H : ∀ z : Z, ∃ (W : Z.Opens) (_ : z ∈ W) (k : L.ι) (hk : W ≤ g ⁻¹ᵁ L.U k) (l : B.ι) (hl : W ≤ B.U l)
      (u : Γ(Z, W)), ∀ j, resG Z hl ((t j).f l) = u * (g.appLE _ W hk).hom ((s j).f k)) :
    toProj (g ≫ f) t ht = g ≫ toProj f s hs := by
  refine (eq_toProj_of_locally ht (by rw [Category.assoc, toProj_str]) fun z => ?_).symm
  obtain ⟨W, hz, k, hk, l, hl, u, e⟩ := H z
  obtain ⟨i, hi⟩ := Opens.mem_iSup.1 (hs.ge (Set.mem_univ (g z)))
  have h₁ : nonzeroLocus (s i) ⊓ L.U k ≤ toProj f s hs ⁻¹ᵁ chart R M i :=
    inf_le_left.trans (toProj_preimage_chart f s hs i).ge
  have h₂ : W ⊓ g ⁻¹ᵁ nonzeroLocus (s i) ≤ g ⁻¹ᵁ (nonzeroLocus (s i) ⊓ L.U k) :=
    le_inf inf_le_right (inf_le_left.trans hk)
  refine ⟨W ⊓ g ⁻¹ᵁ nonzeroLocus (s i), ⟨hz, hi⟩, l, inf_le_left.trans hl, i,
    h₂.trans (g.preimage_mono h₁), resG Z inf_le_left u * (g.appLE _ _ (inf_le_left.trans hk)).hom ((s i).f k),
    fun j => ?_⟩
  have e₁ := congrArg (resG Z (inf_le_left : W ⊓ g ⁻¹ᵁ nonzeroLocus (s i) ≤ W)) (e j)
  have e₂ := congrArg (g.appLE _ _ h₂).hom (sec_eq_pullRatio_toProj_mul f s hs i j k h₁ inf_le_right)
  rw [map_mul, resG_resG, resG_appLE] at e₁
  rw [map_mul, appLE_resG, appLE_resG, appLE_pullRatio] at e₂
  rw [e₁, e₂, mul_assoc, mul_comm (pullRatio _ _ _ _ _)]
end GlobalTheory.ProjSpace
