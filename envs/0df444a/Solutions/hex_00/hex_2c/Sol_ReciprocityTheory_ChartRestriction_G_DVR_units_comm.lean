-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.units_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:26:41.209458+00:00
-- url     : https://prove2.me/submissions/22d1fdd6-6c7d-418a-b186-9119adf2233e

import Definitions.hex_20.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGen
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Theorems.hex_45.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_add
import Theorems.hex_e0.hex_9a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_nsmul
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_b4.hex_88.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_symm
import Theorems.hex_74.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_tau_mul
import Theorems.hex_dc.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gt_nsmul
import Theorems.hex_53.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_DVR_chain_val
import Theorems.hex_21.hex_51.Thm_ReciprocityTheory_ChartRestriction_G_DVR_cPoint_y
import Theorems.hex_ba.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_famMult
import Theorems.hex_89.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_uVal_id
import Theorems.hex_f8.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_uVal_tr
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_0f.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isCub_cubV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
variable {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (F : Type) [Field F] [Algebra (FractionRing R) F]
variable {D F}
variable (hG : GlobalFnsSt) {k : ℕ} (p : QkPt D F k)
  (w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F p.g.b) (DegPre.lineε k))) (hw : w.IsGen)
include hG hw
omit hG hw
namespace ReciprocityTheory.ChartRestriction.G.DVR
theorem _root_.solution (hB : D.TauBimult) (mu α : D.X) (y : (DegPre.BF D F).left) {J} (hJ : Good D.P.L y J) :
    uVal D F k α (cP D _ mu) (DegPre.trPt D F p.g.b) y J *
        val (DegPre.famMult D F k mu α) (fst (TF (R := R) F) D.P.A).left y J *
      (uVal D F k (α + k • mu) p.g.b (𝟙 _) y J *
        val (LB.mulGen D.P.L _ _ _ _ (p.g.s (α + k • mu)) w) (fst (TF (R := R) F) D.P.A).left y J) =
    uVal D F k α p.g.b (DegPre.trPt D F (cP D _ mu)) y J *
        val (LB.mulGen D.P.L _ _ _ _ (p.g.s α) w) (fst (TF (R := R) F) D.P.A).left y J *
      (uVal D F k (α + p.y) (cP D _ mu) (𝟙 _) y J *
        val (DegPre.famMult D F k mu (α + p.y)) (fst (TF (R := R) F) D.P.A).left y J) := by
  have C : IsCub (th D (T := DegPre.BF D F) y J) := isCub_cubV D.cub hJ
  have hm : fst (TF (R := R) F) D.P.A ≫ cP D _ mu = cP D _ mu := comp_cP D _ mu
  have hy : cP D (DegPre.BF D F) p.y = (fst (TF (R := R) F) D.P.A ≫ p.g.b) ^ k := by
    rw [← comp_cP D (fst (TF (R := R) F) D.P.A), cPoint_y]; exact map_pow (preHom (fst (TF (R := R) F) D.P.A)) _ _
  have t₁ := gt_nsmul (fst (TF (R := R) F) D.P.A) hJ p.g α mu k
  have t₂ := tau_mul (fst (TF (R := R) F) D.P.A) hJ hB α p.y mu
  have t₃ := chain_val (fst (TF (R := R) F) D.P.A) hJ p mu
  rw [hy, tau_symm _ hJ (α + p.y), tau_symm _ hJ α] at t₂
  have key := C.comm k _ _ _ (DegPre.prB D F) _ _ _ _ _ _ t₁ t₂ t₃
  rw [uVal_tr, uVal_tr, uVal_id, uVal_id, val_famMult _ hJ, val_famMult _ hJ, val_mul hJ, val_mul hJ, hm, cPoint_add, cPoint_add,
    cPoint_nsmul, hy]
  apply Additive.ofMul.injective
  have key' := congrArg Additive.ofMul key
  simp only [ofMul_mul, ofMul_inv] at key' ⊢
  linear_combination (norm := abel) key'
end ReciprocityTheory.ChartRestriction.G.DVR
