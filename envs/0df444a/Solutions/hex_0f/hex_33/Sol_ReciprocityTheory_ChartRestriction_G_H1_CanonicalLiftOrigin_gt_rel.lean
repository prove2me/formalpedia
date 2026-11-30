-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftOrigin.gt_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:33:45.820081+00:00
-- url     : https://prove2.me/submissions/7a3a2e22-964a-4dba-b0c0-5e387becf810

import Definitions.hex_08.hex_ce.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftTraces
import Definitions.hex_41.hex_19.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_CanonicalLiftOrigin
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_74.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_mul
import Theorems.hex_5f.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_cPoint_zero
import Theorems.hex_b7.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isAdd_iff
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_1e.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isIota_iff
import Theorems.hex_66.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isZero_iff
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.H1 ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftOrigin
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
  {D : DegData V (maximalIdeal V)} {F : Type} [Field F] [Algebra (FractionRing V) F]
  {O : Type} [CommRing O] [StarRing O] [Module O D.toPre.X]
namespace ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftOrigin
theorem _root_.solution (oa : D.toPre.OAct O) (a : O) (g g' h g0 : GtPtF D.toPre F) (z : D.toPre.X)
    (hgt : GtAct oa a g g') (hι : GtPtF.IsIota z h) (hadd : g'.IsAdd h g0) (hz : g0.IsZero)
    (r : LB.Gen (LB.LinComb D.toPre.P.L (rosatiφ D.toPre.P.A (oa.onB.act (star a)) (oa.onB.act a)) rosatiε))
    (hr : r.IsGen)
    (hr0 : LB.Gen.Corr D.toPre.P.L _ _ _ _ (LB.pullGen D.toPre.P.L _ _ r (zero2 D.toPre.P.A)) (LB.oneGen D.toPre.P.L)) :
    g.b ≫ oa.onB.act a = cP D.toPre _ (-z) ∧
      ∀ (χ : D.toPre.X) (y : (TF (R := V) F).left) J, Good D.toPre.P.L y J →
        val (g.s (star a • χ)) (𝟙 _) y J * val r (lift (DegPre.cF D.toPre F χ) g.b).left y J =
          val (D.toPre.tau (-z) χ) (𝟙 (TF (R := V) F).left ≫ jFK (R := V) F) y J := by
  obtain ⟨hb', hs'⟩ := hgt
  rw [isIota_iff] at hι
  obtain ⟨hbh, hsh⟩ := hι
  rw [isAdd_iff] at hadd
  obtain ⟨hb0, hs0⟩ := hadd
  rw [isZero_iff] at hz
  obtain ⟨hz0, hzs⟩ := hz
  have hneg : cP D.toPre (TF (R := V) F) z * cP D.toPre (TF (R := V) F) (-z) = 1 := by
    rw [← cPoint_add, add_neg_cancel, cPoint_zero]
  have h1 : g'.b * h.b = 1 := by rw [← hb0, hz0]
  have hgb : g'.b = cP D.toPre (TF (R := V) F) (-z) := by
    calc g'.b = g'.b * (cP D.toPre (TF (R := V) F) z * cP D.toPre (TF (R := V) F) (-z)) := by
          rw [hneg, _root_.mul_one]
      _ = (g'.b * h.b) * cP D.toPre (TF (R := V) F) (-z) := by rw [hbh, _root_.mul_assoc]
      _ = cP D.toPre (TF (R := V) F) (-z) := by rw [h1, _root_.one_mul]
  refine ⟨hb'.symm.trans hgb, ?_⟩
  intro χ y J hJ
  have e1 : val (g.s (star a • χ)) (𝟙 _) y J * val r (lift (DegPre.cF D.toPre F χ) g.b).left y J =
      val (g'.s χ) (𝟙 _) y J := by
    rw [← val_corr (h := hs' r hr hr0 χ) (r := 𝟙 _), val_mul, val_pull, Category.id_comp]
    all_goals first | exact hJ | rfl
  rw [e1]
  have e2 := hs0 χ y J hJ
  rw [hzs χ y J hJ, _root_.one_mul, hsh χ y J hJ] at e2
  have e4 : th D.toPre y J (cP D.toPre _ χ) g'.b h.b =
      th D.toPre y J (cP D.toPre (TF (R := V) F) χ) (cP D.toPre (TF (R := V) F) (-z))
        (cP D.toPre (TF (R := V) F) z) := by
    rw [hgb, hbh]
  rw [e4] at e2
  have hc3 : IsCub (th D.toPre y J) := isCub_cubV _ hJ
  have e5 : val (D.toPre.tau (-z + z) χ) (𝟙 (TF (R := V) F).left ≫ jFK (R := V) F) y J *
        th D.toPre y J (cP D.toPre (TF (R := V) F) (-z)) (cP D.toPre (TF (R := V) F) z)
          (cP D.toPre (TF (R := V) F) χ) =
      val (D.toPre.tau (-z) χ) (𝟙 (TF (R := V) F).left ≫ jFK (R := V) F) y J *
        val (D.toPre.tau z χ) (𝟙 (TF (R := V) F).left ≫ jFK (R := V) F) y J :=
    tau_mul (σ := 𝟙 (TF (R := V) F)) (hJ := hJ) D.tau_bimult (-z) z χ
  have e6 : val (D.toPre.tau (0 + 0) χ) (𝟙 (TF (R := V) F).left ≫ jFK (R := V) F) y J *
        th D.toPre y J (cP D.toPre (TF (R := V) F) 0) (cP D.toPre (TF (R := V) F) 0)
          (cP D.toPre (TF (R := V) F) χ) =
      val (D.toPre.tau 0 χ) (𝟙 (TF (R := V) F).left ≫ jFK (R := V) F) y J *
        val (D.toPre.tau 0 χ) (𝟙 (TF (R := V) F).left ≫ jFK (R := V) F) y J :=
    tau_mul (σ := 𝟙 (TF (R := V) F)) (hJ := hJ) D.tau_bimult 0 0 χ
  rw [cPoint_zero, hc3.face, _root_.mul_one, add_zero] at e6
  have t0 : val (D.toPre.tau 0 χ) (𝟙 (TF (R := V) F).left ≫ jFK (R := V) F) y J = 1 :=
    mul_left_cancel (e6.symm.trans (_root_.mul_one _).symm)
  rw [neg_add_cancel, t0, _root_.one_mul] at e5
  rw [hc3.s01, hc3.s12, e5] at e2
  exact (mul_right_cancel e2).symm
end ReciprocityTheory.ChartRestriction.G.H1.CanonicalLiftOrigin
