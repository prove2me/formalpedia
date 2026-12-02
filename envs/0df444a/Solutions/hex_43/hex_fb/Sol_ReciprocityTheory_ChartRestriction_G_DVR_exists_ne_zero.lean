-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.exists_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:35:30.201387+00:00
-- url     : https://prove2.me/submissions/94d77b01-df3f-459c-b1bd-c704f6e67291

import Definitions.hex_09.hex_3b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaGenPf
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_a8.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_LevelFrameOfLaws
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Theorems.hex_1e.hex_a6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_ne_zero_of_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_70.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cst_comp
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_03.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_principalPolarisation_exists_unique_section
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_b1.hex_35.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_mul
import Theorems.hex_a8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_one
import Theorems.hex_9b.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_Out_WeightPf_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out IsLocalRing TG ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
variable {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {D : DegData R (maximalIdeal R)}
  {A : PolAV (Spec (CommRingCat.of (FractionRing R)))} {G : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G]
  (U : Unif (maximalIdeal R) D A G)
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hT : SecTwistSt) : ∃ σ : H0 U.LG.L 1, ¬ ∀ j, σ.f j = 0 := by
  obtain ⟨b, hb⟩ := principalPolarisation_exists_unique_section hT A
  obtain ⟨i, y, hy, hne⟩ := ne_zero_of_gen hb
  obtain ⟨w, hw⟩ := LBIso.symm U.ext
  have hL := U.LG.isLB
  obtain ⟨s', hs'⟩ := sec_pull_down ((isGen_iff w).1 hw) A.isLB (pull_isLB hL _) b
  obtain ⟨s, hs⟩ := exists_sec hL (φ := fun _ : PUnit => pullback.fst G.hom (jK R)) (ε := fun _ => 1)
    (φ' := fun _ : Fin 1 => pullback.fst G.hom (jK R)) (ε' := fun _ => ((1 : ℕ) : ℤ)) (fun V _ h => by simp) s'
  obtain ⟨F, ⟨r, hr, σ, f, h₁, -, -⟩, -⟩ := (U.expand 1 le_rfl).1 s
  refine ⟨σ, fun h0 => hne ?_⟩
  let ρ := U.gen.inv.left
  have e : ρ ≫ U.gen.hom.left = 𝟙 _ := congrArg (fun q => q.left) U.gen.inv_hom_id
  choose J hJ using fun χ : A.A.left ⟶ G.left => exists_chart hL (χ y)
  have m := Good.mem hJ (fun _ : Fin 1 => pullback.fst G.hom (jK R)) ρ
  have m' := Good.mem hJ (fun _ : PUnit => pullback.fst G.hom (jK R)) ρ
  have k := hs' _ ρ y i _ ((congrArg (fun q => q y ∈ A.L.U i) e).mpr hy) m'
  rw [e] at k
  have k₂ := congrArg (gs ρ y _) (h₁ (fun _ => J (ρ ≫ pullback.fst G.hom (jK R))) (fun _ => J (ρ ≫ pullback.fst G.hom (jK R)))
    (by rintro (a | a) (c | c) _ <;> rfl))
  have mm : ρ y ∈ LB.wchart U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK R)) (fun _ => J (ρ ≫ pullback.fst G.hom (jK R))) ⊓
      LB.wchart U.LG.L (fun _ : Fin 1 => pullback.fst G.hom (jK R) ≫ 𝟙 _) (fun _ => J (ρ ≫ pullback.fst G.hom (jK R))) := ⟨m, m⟩
  have k₀ := (gs_zero ρ y _ mm).symm.trans ((congrArg (gs ρ y _) ((map_zero _).symm.trans (congrArg _ ((map_zero _).symm.trans
    (congrArg _ (h0 _).symm))))).trans k₂)
  have k₃ := (k₀.trans (gs_mul ρ y _ mm _ _)).trans (congrArg₂ (· * ·) (gs_constFn (pullback.snd G.hom (jK R) ≫ jK R) _ ρ y mm r)
    ((gs_res ρ y inf_le_left mm _).trans (hs _ ρ y J hJ)))
  have hu : IsUnit (cst (ρ ≫ pullback.snd G.hom (jK R) ≫ jK R) y r) := by
    rw [← Category.assoc, (cst_comp _ (algebraMap R (FractionRing R)) y r : cst (_ ≫ jK R) y r = _)]
    exact IsUnit.of_mul_eq_one _ ((cst_mul _ y _ (algebraMap R (FractionRing R) r)⁻¹).symm.trans (by
      rw [mul_inv_cancel₀ ((map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 hr), cst_one]))
  exact k.trans ((congrArg _ ((hu.mul_right_eq_zero).1 k₃.symm)).trans (mul_zero _))
end ReciprocityTheory.ChartRestriction.G.DVR
