-- Prove2me | solution 1 for GlobalTheory.UU.SchurComp.phi_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:12:21.898714+00:00
-- url     : https://prove2.me/submissions/7509e898-6dc2-4f69-bf19-755029bf6886

import Mathlib
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_5b.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFLinear
import Definitions.hex_05.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ChainVal
import Definitions.hex_e2.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProportionalField
import Definitions.hex_c4.hex_33.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ProportionalRaw
import Theorems.hex_ac.hex_21.Thm_GlobalTheory_UU_SchurComp_sec_ext
import Theorems.hex_dd.hex_5d.Thm_GlobalTheory_UU_SchurComp_exists_phi
import Theorems.hex_93.hex_11.Thm_GlobalTheory_UU_SchurComp_phiRaw_val
import Theorems.hex_66.hex_7a.Thm_GlobalTheory_UU_SchurComp_exists_shift
import Theorems.hex_4b.hex_44.Thm_GlobalTheory_UU_SchurComp_trPt_comp
import Theorems.hex_0c.hex_cf.Thm_GlobalTheory_UU_phi_comm
import Theorems.hex_b0.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_phi
import Theorems.hex_78.hex_cd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_trF_eq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
open ReciprocityTheory.ChartRestriction.G.DVR
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.SchurComp
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
namespace GlobalTheory.UU.SchurComp
theorem _root_.solution (hG : GlobalFnsSt) {k : ℕ} {g : GtPtF D F} (hg : GtTors D k g)
    {w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F g.b) (DegPre.lineε k))} (hw : w.IsGen) {α mu : D.X}
    (u : LB.Gen (LB.LinComb D.P.L (DegPre.deltaφ D F k α mu) (DegPre.deltaε k))) (hu : u.IsGen) {s s' t t' : Raw D F k}
    (hs : PhiRaw D F k 0 g w s s') (ht : PhiRaw D F k 0 g w t t')
    (h : ∀ z J, Good D.P.L z J → sval (s (α + k • mu)) (𝟙 _) z J =
      sval (t α) (DegPre.trF D F mu).left z J * (val u (𝟙 _) z J).val)
    (z : (DegPre.BF D F).left) (J) (hJ : Good D.P.L z J) :
    sval (s' (α + k • mu)) (𝟙 _) z J = sval (t' α) (DegPre.trF D F mu).left z J * (val u (𝟙 _) z J).val := by
  obtain ⟨p, hp, hc⟩ := exists_phi hG hg w hw α
  obtain ⟨p', hp', hc'⟩ := exists_phi hG hg w hw (α + k • mu)
  obtain ⟨s₁, h₁⟩ := exists_shift u hu (t α)
  have e : s (α + k • mu) = s₁ := sec_ext (sec_ext_val D.P.isLB fun y J hJ => (h y J hJ).trans (by
    rw [h₁ _ _ y J hJ, Category.id_comp]))
  have c : (DegPre.trPt D F g.b).left ≫ (DegPre.trF D F mu).left =
      (DegPre.trF D F mu).left ≫ (DegPre.trPt D F g.b).left := by
    rw [trF_eq, ← Over.comp_left, ← Over.comp_left, trPt_comp, trPt_comp, mul_comm]
  have k₁ := congrArg Units.val (phi_comm hG R D F k g hg α mu w u p p' hw hu hp hp' hc hc' z J hJ)
  rw [Units.val_mul, Units.val_mul] at k₁
  rw [phiRaw_val hs hp' hc' _ z hJ, phiRaw_val ht hp hc _ z hJ, e, h₁ _ _ z J hJ, Category.id_comp, c,
    _root_.mul_assoc, _root_.mul_assoc, mul_comm (val u _ z J).val, k₁, mul_comm (val u _ z J).val]
end GlobalTheory.UU.SchurComp
