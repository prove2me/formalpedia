-- Prove2me | solution 1 for GlobalTheory.MoveCalc.Carry.smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:09:19.248822+00:00
-- url     : https://prove2.me/submissions/f927eb2c-6b43-413f-8ed1-3fe1ac155939

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
import Theorems.hex_a8.hex_bc.Thm_GlobalTheory_MoveCalc_mem_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MoveCalc
variable {X Y Y' Y'' : Scheme.{0}} {L : LB X} {F : X ⟶ X}
namespace GlobalTheory.MoveCalc
namespace Carry
theorem _root_.solution {w : LB.Iso L (L.pull F)} {B : Scheme.{0}} {p : Y ⟶ X} {p' : Y' ⟶ X} {pm : Y ⟶ Y'}
    (hpm : pm ≫ p' = p ≫ F) {f : Y ⟶ B} {f' : Y' ⟶ B} (hf : pm ≫ f' = f) (t : Γ(B, ⊤))
    {a : Fam L p} {a' : Fam L p'} (h : Carry w pm a a') :
    Carry w pm (fun i => (Y.presheaf.map (homOfLE le_top).op).hom (f.appTop.hom t) * a i)
      (fun i => (Y'.presheaf.map (homOfLE le_top).op).hom (f'.appTop.hom t) * a' i) := by
  intro Z r z i j hi hj
  have e : p' (pm (r z)) = F (p (r z)) := congrArg (fun g : Y ⟶ X => g (r z)) hpm
  have m' : (r ≫ pm) z ∈ LB.wchart L (fun _ : Fin 1 => p') (fun _ => i) :=
    mem_chart.2 (by show p' (pm (r z)) ∈ _; rw [e]; exact hi)
  have m : r z ∈ LB.wchart L (fun _ : Fin 1 => p) (fun _ => j) := mem_chart.2 hj
  have c' := (gs_res (r ≫ pm) z le_top m' (f'.appTop.hom t)).trans (gs_pull (r ≫ pm) f' z ⊤ trivial t)
  have c := (gs_res r z le_top m (f.appTop.hom t)).trans (gs_pull r f z ⊤ trivial t)
  rw [Category.assoc, hf] at c'
  refine (gs_mul _ z _ m' _ _).trans (Eq.trans ?_ (congrArg _ (gs_mul _ z _ m _ _).symm))
  rw [c, c', h Z r z i j hi hj, mul_left_comm]
end Carry
end GlobalTheory.MoveCalc
