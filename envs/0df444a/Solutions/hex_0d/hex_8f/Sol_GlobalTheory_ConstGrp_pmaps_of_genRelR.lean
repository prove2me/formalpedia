-- Prove2me | solution 1 for GlobalTheory.ConstGrp.pmaps_of_genRelR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:07:26.097521+00:00
-- url     : https://prove2.me/submissions/d7e53ca7-229e-4023-89e8-d79c932b54e0

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_d9.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueIsPointOfDualNumber
import Definitions.hex_21.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubicalSymmetryTransport
import Definitions.hex_fe.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PulledComparisonEven
import Definitions.hex_cb.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PmapsOfGenRelR
import Theorems.hex_93.hex_56.Thm_GlobalTheory_CubTransport_exists_pmaps
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_fe.hex_ac.Thm_ReciprocityTheory_ChartRestriction_G_DVR_linComb_cover
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_3c.hex_74.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_genRelR_iff
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a9.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_injective
import Theorems.hex_c5.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_toStkA_valR
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_84.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_linComb_cover
import Theorems.hex_d5.hex_aa.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ratio_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ConstGrp
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
namespace GlobalTheory.ConstGrp
theorem _root_.solution {A : Type} [CommRing A] [IsLocalRing A] {B B₀ : Scheme.{0}} {M : LB B} {M₀ : LB B₀}
    {φ : B ⟶ B₀} {w : LB.Iso M (M₀.pull φ)} (hw : PGen w) (hM : M.IsLB) (hM₀ : M₀.IsLB) {K : Type} [Fintype K]
    {ε : K → ℤ} {pt : K → (Sp A ⟶ B)} {pt₀ : K → (Sp A ⟶ B₀)} {t : LB.Gen (LB.LinComb M pt ε)}
    {t₀ : LB.Gen (LB.LinComb M₀ pt₀ ε)} (ht : t.IsGen) (ht₀ : t₀.IsGen) (h : GenRelR w t t₀) :
    PMaps w pt pt₀ ε t t₀ (𝟙 _) := by
  obtain ⟨hp, hv⟩ := (genRelR_iff w t t₀).1 h
  have hc : ∀ k, pt k ≫ φ = 𝟙 _ ≫ pt₀ k := fun k => (hp k).trans (Category.id_comp _).symm
  obtain ⟨a, ha, H⟩ := CubTransport.exists_pmaps hw hM₀ hM (𝟙 _) hc t₀ ht₀
  obtain ⟨ρ, hρ⟩ := TLinPf.ratio_glue _ (TLinPf.linComb_cover M hM pt ε) a t ha ht
  have hr : ∀ (Z : Scheme.{0}) (r : Z ⟶ Sp A) (z : Z) (q : K → M.ι), r z ∈ LB.wchart M pt q →
      gm r z (LB.wchart M pt q) (a.s q) = gm r z ⊤ ρ * gm r z (LB.wchart M pt q) (t.s q) := fun Z r z q hq =>
    (congrArg (gm r z _) (hρ q)).trans ((map_mul _ _ _).trans (congrArg₂ (· * ·) (gm_res r z le_top hq ρ) rfl))
  have h1 : gm (𝟙 (Sp A)) (cpt A) ⊤ ρ = 1 := by
    choose q hq using fun k => exists_chart hM (pt k (cpt A))
    choose p hp' using fun k => exists_chart hM₀ (φ (pt k (cpt A)))
    have e₁ := H _ (𝟙 _) (cpt A) p q hp' hq
    have e₂ := Units.ext (hv q p hp' hq)
    rw [hr _ _ _ q (Set.mem_iInter.2 hq)] at e₁
    simp only [Category.id_comp] at e₁
    rw [← e₂] at e₁
    exact (mul_eq_right.1 (mul_left_cancel e₁).symm)
  have h2 : ρ = 1 := by
    have e₁ := toStkA_valR (𝟙 (Sp A)) ⊤ (cpt A) le_rfl ρ
    have e₂ := toStkA_valR (𝟙 (Sp A)) ⊤ (cpt A) le_rfl 1
    rw [h1] at e₁
    rw [map_one] at e₂
    have e₃ := toStkA_injective (e₁.trans e₂.symm)
    refine unit_ext fun z _ => Units.ext ?_
    rw [← toStkA_valR (𝟙 (Sp A)) ⊤ z le_rfl, ← toStkA_valR (𝟙 (Sp A)) ⊤ z le_rfl, e₃]
  intro Z r z p q hp hq
  rw [H Z r z p q hp hq, hr Z r z q (Set.mem_iInter.2 hq), h2, map_one, _root_.one_mul]
end GlobalTheory.ConstGrp
