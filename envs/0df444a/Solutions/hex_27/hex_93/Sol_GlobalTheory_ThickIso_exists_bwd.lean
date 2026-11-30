-- Prove2me | solution 1 for GlobalTheory.ThickIso.exists_bwd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:58:54.130094+00:00
-- url     : https://prove2.me/submissions/d3e646a4-7854-4db8-b812-96ce3a33cff8

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_dd.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRatioPoints
import Definitions.hex_3c.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGrpPullbackThick
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GtCoordCompatOfPull
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsThickIsoOfIsPullDeg
import Theorems.hex_cf.hex_33.Thm_P2M_GlobalTheory_ThickIso_O__congr_43baebe4417b
import Theorems.hex_bb.hex_a0.Thm_GlobalTheory_ThickIso_exists_of_vals
import Theorems.hex_32.hex_a3.Thm_GlobalTheory_ThickIso_alg_down
import Theorems.hex_2d.hex_26.Thm_GlobalTheory_ThickIso_cub_lam_char
import Theorems.hex_19.hex_22.Thm_GlobalTheory_ThickIso_val_t_mul_id
import Theorems.hex_c4.hex_26.Thm_GlobalTheory_ThickIso_prod_lam_id
import Theorems.hex_63.hex_b9.Thm_GlobalTheory_TorusCoordPull_exists_pmaps
import Theorems.hex_78.hex_08.Thm_GlobalTheory_TorusCoordPull_val_of_pmaps
import Theorems.hex_1d.hex_3c.Thm_P2M_GlobalTheory_TorusCoordPull_O__pull_be9eb376d61b
import Theorems.hex_bd.hex_52.Thm_P2M_GlobalTheory_TorusCoordPull_exists_good__38f148e1dff0
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThickIso
open GlobalTheory.TorusCoord GlobalTheory.TorusCoordPull
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D D' : DegPre R}
variable (hD : IsPullDeg (RingHom.id R) D D')
variable {e : ℕ} {G G' : Over (Spec (CommRingCat.of R))} [GrpObj G] [IsCommMonObj G] [GrpObj G'] [IsCommMonObj G']
  (g : GtCoord I D e G) (g' : GtCoord I D' e G')
variable {hD g g'}
variable (hD g g')
namespace GlobalTheory.ThickIso
theorem _root_.solution (hG : GlobalFnsSt) : ∃ k : (thickObj R I e G).left ⟶ (thickObj R I e G').left,
    ∀ (W : Scheme.{0}) (r : W ⟶ (thickObj R I e G).left), Rel hD g g' (r ≫ k) r := by
  have hwg : PGen hD.w := (isGen_iff hD.w).mp hD.w_gen
  let T : Over (Spec (CommRingCat.of R)) := (Over.map (thick R I e)).obj (thickObj R I e G)
  let b : T ⟶ D'.P.A := g.pG ≫ inv (abHom hD)
  have hb : b ≫ abHom hD = g.pG := by simp [b]
  have hbl : b.left ≫ abMap hD = 𝟙 _ ≫ g.pG.left := by
    rw [Category.id_comp, ← abHom_left, ← Over.comp_left, hb]
  have key : ∀ χ : D'.X, ∃ a : LB.Gen (LB.LinComb D'.P.L (D'.Oφ b χ) Oinvε), a.IsGen ∧
      PMaps hD.w (D'.Oφ b χ) (D.Oφ g.pG (hD.xe χ)) Oinvε a (g.t (hD.xe χ)) (𝟙 _) :=
    fun χ => exists_pmaps hwg D.P.isLB D'.P.isLB (fun k => Oφ_pull hD g.pG b (𝟙 _) hbl χ k) (g.t _) (g.t_gen _)
  choose s hs hP using key
  have hval : ∀ χ (Z : Scheme.{0}) (r : Z ⟶ T.left) (z : Z) J J', Good D.P.L z J → Good D'.P.L z J' →
      val (g.t (hD.xe χ)) r z J = (∏ k, om hD.w z J J' (r ≫ D'.Oφ b χ k) ^ Oinvε k) * val (s χ) r z J' := by
    intro χ Z r z J J' hJ hJ'
    have := val_of_pmaps (fun k => Oφ_pull hD g.pG b (𝟙 _) hbl χ k) (hP χ) r hJ hJ'
    rwa [Category.comp_id] at this
  have hm : ∀ (χ₁ χ₂ : D'.X) y J', Good D'.P.L y J' → val (s (χ₁ + χ₂)) (𝟙 _) y J' *
      cubV D'.cub y J' (cP D' T χ₁) (cP D' T χ₂) b = val (s χ₁) (𝟙 _) y J' * val (s χ₂) (𝟙 _) y J' := by
    intro χ₁ χ₂ y J' hJ'
    obtain ⟨J, hJ⟩ := TorusCoordPull.exists_good' D.P.isLB y
    have e12 := hval (χ₁ + χ₂) _ (𝟙 _) y J J' hJ hJ'
    have e1 := hval χ₁ _ (𝟙 _) y J J' hJ hJ'
    have e2 := hval χ₂ _ (𝟙 _) y J J' hJ hJ'
    rw [prod_lam_id] at e12 e1 e2
    have hs1 : val (g.t (hD.xe (χ₁ + χ₂))) (𝟙 _) y J = val (g.t (hD.xe χ₁ + hD.xe χ₂)) (𝟙 _) y J :=
      congrArg (fun x => val (g.t x) (𝟙 _) y J) (map_add _ _ _)
    rw [hs1] at e12
    have hc := cub_lam_char hD hG hJ hJ' χ₁ χ₂ b
    rw [hb] at hc
    exact alg_down (val_t_mul_id g _ _ y J hJ) e12 e1 e2 hc
  obtain ⟨x, hx1, hx2⟩ := exists_of_vals g' (thickObj R I e G).hom rfl b (D'.Oφ b) (fun _ _ => rfl) s hs hm
  refine ⟨x, fun W r => ⟨?_, fun χ w J J' hJ hJ' => ?_⟩⟩
  · simp only [Category.assoc]
    rw [← Category.assoc x, ← hx1, hbl, Category.id_comp]
  · rw [hval χ W r w J J' hJ hJ', hx2 χ W r w J' hJ']
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Oφ_congr b g'.pG r (r ≫ x) (by rw [Category.assoc, ← hx1]) χ k]
end GlobalTheory.ThickIso
