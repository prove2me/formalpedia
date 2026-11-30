-- Prove2me | solution 1 for GlobalTheory.ArcPull.exists_lineUp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:39.382976+00:00
-- url     : https://prove2.me/submissions/58ac536c-17bc-4f65-8c90-f25c30304472

import Mathlib
import Definitions.hex_60.hex_da.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PullQkSurjective
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Theorems.hex_82.hex_4e.Thm_GlobalTheory_ArcPull_exists_up_om
import Theorems.hex_cb.hex_db.Thm_GlobalTheory_ArcPull_one_proj
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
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
open GlobalTheory GlobalTheory.ArcPull
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R'] {φ : R →+* R'} {D : DegPre R}
  {D' : DegPre R'} (hD : IsPullDeg φ D D') {F : Type} [Field F] [Algebra (FractionRing R) F]
  [Algebra (FractionRing R') F]
variable {hD} {κ : (DegPre.BF D' F).left ⟶ (DegPre.BF D F).left} {κ' : (DegPre.BF D F).left ⟶ (DegPre.BF D' F).left}
  (hκ : IsFibreIso hD κ κ')
include hκ
omit hκ
variable (hD)
namespace GlobalTheory.ArcPull
theorem _root_.solution (hF : Compat φ F) {k : ℕ} {b : TF (R := R) F ⟶ D.P.A} {b' : TF (R := R') F ⟶ D'.P.A}
    (hb : b'.left ≫ proj hD = b.left) (w' : LB.Gen (LB.LinComb D'.P.L (DegPre.lineφ D' F b') (DegPre.lineε k)))
    (hw' : w'.IsGen) : ∃ w : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D F b) (DegPre.lineε k)), w.IsGen ∧
      ∀ (y : Sp F) J J', Good D.P.L y J → Good D'.P.L y J' → vS w y J =
        om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left ^ k * (om hD.w y J J' b'.left ^ k)⁻¹ * vS w' y J' := by
  obtain ⟨w, hw, vw⟩ := exists_up_om (Y := Sp F) ((isGen_iff _).1 hD.w_gen) D.P.isLB D'.P.isLB (DegPre.lineφ D' F b')
    (DegPre.lineφ D F b) _ (fun i => by
      fin_cases i
      · exact (one_proj hD (T := TF (R := R) F) (T' := TF (R := R') F) (𝟙 _)
          (hF.base.trans (Category.id_comp _).symm)).trans (Category.id_comp _)
      · exact hb) w' hw'
  refine ⟨w, hw, fun y J J' hJ hJ' => (vw y J J' hJ hJ').trans (congrArg₂ (· * ·) ?_ rfl)⟩
  rw [Fin.prod_univ_two]
  show om hD.w y J J' (1 : TF (R := R') F ⟶ D'.P.A).left ^ (k : ℤ) * om hD.w y J J' b'.left ^ (-(k : ℤ)) = _
  rw [zpow_neg, zpow_natCast, zpow_natCast]
end GlobalTheory.ArcPull
