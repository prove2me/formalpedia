-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit.unit_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:12:17.942215+00:00
-- url     : https://prove2.me/submissions/3b5631a6-01da-4d44-a825-d935d4628614

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_1b.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperHasPowerFns
import Definitions.hex_51.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNormalisedGen
import Definitions.hex_5e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsAppTopEqOfEffectiveEpi
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_d4.hex_23.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitTrivialOnBothAxes
import Theorems.hex_f1.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FrGauge_FibUnit_exists_descent
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_4a.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Rosenlicht_appTop_comp_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Conj GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl Formalism.L2.Pj GlobalTheory.CompanionTheory.Ar.Flat.FrGauge
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}}
variable {G B : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj B] {Ch : Type} [AddCommGroup Ch] [Module.Free ℤ Ch]
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
theorem _root_.solution (q : G ⟶ B) [IsMonHom q] [Flat q.left] [Surjective q.left] [QuasiCompact q.left]
    (i : splitTorus S Ch ⟶ G) [IsMonHom i] (hk : IsPullback i (toUnit _) q (η : 𝟙_ _ ⟶ B))
    [IsIntegral (G ⊗ G).left] (hB : Function.Surjective (B ⊗ B).hom.appTop.hom) (u : Γ((G ⊗ G).left, ⊤)ˣ)
    (h0 : pb (lift (1 : G ⟶ G) (𝟙 G)).left u = 1) (h1 : pb (lift (𝟙 G) (1 : G ⟶ G)).left u = 1) : u = 1 := by
  obtain ⟨c, hc⟩ := exists_descent q i hk u h0 h1
  obtain ⟨b, rfl⟩ := hB c
  have hw : (lift (fst G G ≫ q) (snd G G ≫ q)).left ≫ (B ⊗ B).hom = (G ⊗ G).hom :=
    Over.w (lift (fst G G ≫ q) (snd G G ≫ q))
  rw [← Rosenlicht.appTop_comp_apply, hw] at hc
  have hv : (lift (1 : G ⟶ G) (𝟙 G)).left ≫ (G ⊗ G).hom = G.hom := Over.w (lift (1 : G ⟶ G) (𝟙 G))
  have hs : (η : 𝟙_ (Over S) ⟶ G).left ≫ G.hom = 𝟙 S := Over.w (η : 𝟙_ (Over S) ⟶ G)
  have hb : b = 1 := by
    have e1 := congrArg Units.val h0
    simp only [Units.coe_map, Units.val_one] at e1
    have e2 : (lift (1 : G ⟶ G) (𝟙 G)).left.appTop.hom ((G ⊗ G).hom.appTop.hom b) = 1 := by
      rw [hc]; exact e1
    rw [← Rosenlicht.appTop_comp_apply, hv] at e2
    have e3 := congrArg (η : 𝟙_ (Over S) ⟶ G).left.appTop.hom e2
    rw [← Rosenlicht.appTop_comp_apply, hs, map_one] at e3
    simpa using e3
  apply Units.ext
  rw [← hc, hb, map_one, Units.val_one]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.FibUnit
