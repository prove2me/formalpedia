-- Prove2me | solution 1 for GlobalTheory.SymLiftMul.tval_trans
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:54:30.794066+00:00
-- url     : https://prove2.me/submissions/a373114b-ed91-4035-a1b0-61459b618bc3

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ba.hex_de.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThGerm
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_a3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ThetaGrpActsLinearly
import Definitions.hex_5a.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsIffCommIsOfAndLiftSubsingleton
import Definitions.hex_75.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_UniversalSymLiftMulOdd
import Theorems.hex_b9.hex_97.Thm_GlobalTheory_CommutatorPairing_lift_translPt
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SymLiftMul
open GlobalTheory.CommPairing GlobalTheory.ThetaAct GlobalTheory.GlobalLift
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {k : ℤ} {T T' : Over S}
namespace GlobalTheory.SymLiftMul
theorem _root_.solution (θ : ThetaGrp A L k T) (σ : T' ⟶ T) {z : T'.left} {J J'} (hJ : Good L z J) (hJ' : Good L z J')
    (y : T' ⟶ A) : tval θ (lift σ y).left z J =
      gm y.left z (L.U (J y.left) ⊓ L.U (J' y.left)) (L.g _ _) ^ k *
        (gm ((σ ≫ θ.pt) * y).left z (L.U (J ((σ ≫ θ.pt) * y).left) ⊓ L.U (J' ((σ ≫ θ.pt) * y).left)) (L.g _ _) ^ k)⁻¹ *
        tval θ (lift σ y).left z J' := by
  have e0 : (lift σ y).left ≫ (snd T A).left = y.left := by
    rw [← Over.comp_left, CartesianMonoidalCategory.lift_snd]
  have e1 : (lift σ y).left ≫ (translPt A θ.pt).left = ((σ ≫ θ.pt) * y).left := by
    rw [← Over.comp_left, GlobalTheory.CommutatorPairing.lift_translPt]
  unfold tval val
  refine (gen_trans θ.isGen (lift σ y).left z (Good.mem hJ _ _) (Good.mem hJ' _ _)).trans ?_
  refine congrArg₂ (· * ·) ?_ rfl
  unfold trF
  rw [Fin.prod_univ_two, ← e0, ← e1, ← zpow_neg]
  rfl
end GlobalTheory.SymLiftMul
