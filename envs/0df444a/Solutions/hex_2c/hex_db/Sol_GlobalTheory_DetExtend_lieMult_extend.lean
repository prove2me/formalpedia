-- Prove2me | solution 1 for GlobalTheory.DetExtend.lieMult_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:32:35.759054+00:00
-- url     : https://prove2.me/submissions/3b1f4fa6-fb71-46fc-844c-dba91430f833

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_4a.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RankPf
import Definitions.hex_6b.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPushEquiv
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffOfFieldExtension
import Theorems.hex_ab.hex_b0.Thm_GlobalTheory_DetExtend_exists_oAct_pullback
import Theorems.hex_e8.hex_f2.Thm_GlobalTheory_DetExtend_lieMult_fibre
import Theorems.hex_a8.hex_9e.Thm_GlobalTheory_DetExtend_lieMult_iff_finrank
import Theorems.hex_6d.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_Chart_finrank_eig_bc
import Theorems.hex_d5.hex_5e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_inj
import Theorems.hex_60.hex_00.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_left
import Theorems.hex_25.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_Chart_pushR_map
import Theorems.hex_3a.hex_5d.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tanBC_alg
import Theorems.hex_13.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_inj
import Theorems.hex_3c.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_tvec_tmap
import Theorems.hex_e3.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Chart_univChartLoc
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.DetExtend
open ReciprocityTheory.ChartRestriction.G.Chart (tvec tmap eigLat fB pushR dualMapA)
namespace GlobalTheory.DetExtend
theorem _root_.solution {S : Scheme.{0}} {G : Over S} [GrpObj G] [Smooth G.hom] {K Ω : Type} [Field K] [Field Ω]
    (i : K →+* Ω) (x : Sp K ⟶ S) {O : Type} [CommRing O] (act : OAct O G) (τ : O →+* K) (N : ℕ) :
    LieMult act (spMap i ≫ x) (i.comp τ) N ↔ LieMult act x τ N := by
  let _ := i.toAlgebra
  obtain ⟨a₁, h₁⟩ := exists_oAct_pullback x act
  have E₁ := lieMult_fibre x act a₁ h₁ (𝟙 _) τ N
  rw [Category.id_comp] at E₁
  rw [← E₁, ← lieMult_fibre x act a₁ h₁]
  have : Smooth ((Over.pullback x).obj G).hom := inferInstanceAs (Smooth (pullback.snd G.hom x))
  generalize_proofs at *
  set G₁ := (Over.pullback x).obj G
  obtain ⟨a₂, h₂⟩ := exists_oAct_pullback (fB K Ω) a₁
  have E₂ := lieMult_fibre (fB K Ω) a₁ a₂ h₂ (𝟙 _) (i.comp τ) N
  rw [Category.id_comp] at E₂
  refine E₂.symm.trans ?_
  have := a₁.hom
  have := a₂.hom
  obtain ⟨n, y, hy⟩ := Chart.univChartLoc G₁
  obtain ⟨y', hy', hc⟩ := Chart.tanBC_alg (R' := Ω) G₁ n y hy
  have hpt : ∀ c : Fin n → K, pushR G₁ (tvec (x := y') (algebraMap K Ω ∘ c)) =
      Chart.spMap (dualMapA K Ω) ≫ tvec (x := y) c := fun c =>
    Over.OverMorphism.ext (by rw [Chart.pushR_left, hc c]; rfl)
  have hL : ∀ a (c : Fin n → K), tmap hy' (a₂.act a) (algebraMap K Ω ∘ c) =
      algebraMap K Ω ∘ tmap hy (a₁.act a) c := fun a c => by
    apply Chart.tvec_inj hy'
    apply Chart.pushR_inj G₁
    rw [Chart.tvec_tmap hy', h₂, Chart.pushR_map, hpt, hpt, Chart.tvec_tmap hy, Category.assoc]
  have hr : Module.finrank K (eigLat hy a₁.act fun a => τ a) =
      Module.finrank Ω (eigLat hy' a₂.act fun a => i.comp τ a) :=
    Chart.finrank_eig_bc (fun a => tmap hy (a₁.act a)) (fun a => tmap hy' (a₂.act a)) hL τ
  rw [lieMult_iff_finrank a₂ hy', lieMult_iff_finrank a₁ hy, hr]
end GlobalTheory.DetExtend
