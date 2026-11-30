-- Prove2me | solution 1 for GlobalTheory.AbelianLetters.TorusRatio.isZero_of_isAdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:25:37.091129+00:00
-- url     : https://prove2.me/submissions/ac34c38d-082e-4059-b4ca-97f7d47eff77

import Mathlib
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
import Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusCoordinateRatioEqTorusCoordOverOrigin
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor CategoryTheory.MonObj GlobalTheory.AbelianLetters
open GlobalTheory GlobalTheory.AbelianLetters GlobalTheory.AbelianLetters.TorusRatio
namespace GlobalTheory.AbelianLetters.TorusRatio
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] {D : Out.DegPre R} {T : Over (Sp R)}
    {g : Out.GtPt D T} (hb : g.b = 1) (h : Out.GtPt.IsAdd g g g) (χ : D.X) :
    LB.Gen.Corr D.P.L _ _ _ _ (g.s χ) (LB.oneGen D.P.L) := by
  refine corr_of_val D.P.isLB fun y J hJ => ?_
  have e := ((val_mul hJ _ _ _).trans (congrArg₂ (· * ·) rfl (val_pull hJ _ _ _))).symm.trans
    ((val_corr hJ (h.2 χ) (𝟙 _)).trans (val_mul hJ _ _ _))
  have c1 : TorusCoord.cubVal (𝟙 _ ≫ (lift (Out.DegPre.cT D T χ) (lift g.b g.b)).left) y J = 1 := by
    rw [Category.id_comp, hb]
    exact (isCub_cubV D.cub hJ).face₂ _ _
  have e2 := (congrArg (val (g.s χ) (𝟙 _) y J * ·) c1).symm.trans e
  rw [_root_.mul_one] at e2
  exact (mul_eq_left.1 e2.symm).trans (val_one _).symm
end GlobalTheory.AbelianLetters.TorusRatio
