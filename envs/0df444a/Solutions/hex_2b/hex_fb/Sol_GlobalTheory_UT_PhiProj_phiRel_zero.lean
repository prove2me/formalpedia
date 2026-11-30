-- Prove2me | solution 1 for GlobalTheory.UT.PhiProj.phiRel_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:16:52.610799+00:00
-- url     : https://prove2.me/submissions/f74687d7-fd79-425c-a98e-340262ec9430

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_1f.hex_2e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullUUnitsCompatGeneric
import Definitions.hex_d6.hex_32.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_PhiPow
import Definitions.hex_94.hex_84.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsShiftedNormalisation
import Definitions.hex_49.hex_02.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsGenMul
import Definitions.hex_2e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsFrameRatio
import Definitions.hex_a1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaOperatorsProjectiveRepresentation
import Theorems.hex_0d.hex_27.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__8d4277abb339
import Theorems.hex_d0.hex_5f.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_face__944b82dcaa95
import Theorems.hex_2e.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_DVR_phiRel_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_c9.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_corr_of_val
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV
import Theorems.hex_22.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_corr
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_86.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_H1_trPt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PhiProj
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.UT.PhiProj
theorem _root_.solution (hG : GlobalFnsSt) {k : ℕ} (p : QkPt D F k) (w : Frm D F k p.g.b) (hy : p.y = 0)
    (hg : p.g.IsZero) (hw : FrmOne w) (s : Fam D F k) : PhiRel D F k p w s s := by
  have hb : p.g.b = 1 := hg.1
  have hcorr : LB.Gen.Corr D.P.L _ _ _ _ w (LB.oneGen D.P.L) :=
    corr_of_val D.P.isLB fun z J hJ => (hw.2 z J hJ).trans (val_one _).symm
  refine (phiRel_iff hG p w hw.1 s s).2 fun α β hβ T ρ z J hJ => ?_
  obtain rfl : α = β := by rw [← hβ, hy, add_zero]
  have C : IsCub (th D z J) := isCub_cubV D.cub hJ
  have e₁ : ρ ≫ DegPre.trPt D F p.g.b = ρ := by rw [hb, H1.trPt_one, Category.comp_id]
  have e₂ : uVal D F k α p.g.b ρ z J = 1 := by
    have e : ρ ≫ fst (TF (R := R) F) D.P.A ≫ p.g.b = 1 := by rw [hb, MonObj.comp_one, MonObj.comp_one]
    rw [uVal, e, C.face₃, inv_one, _root_.mul_one]
    exact Finset.prod_eq_one fun _ _ => C.face₂ _ _
  rw [e₁, e₂, val_mul hJ, val_corr hJ (hg.2 α), val_corr hJ hcorr, val_one, _root_.mul_one, _root_.mul_one,
    Units.val_one, _root_.mul_one]
end GlobalTheory.UT.PhiProj
