-- Prove2me | solution 1 for GlobalTheory.FrameLift.rel_scal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:55:30.11021+00:00
-- url     : https://prove2.me/submissions/db577fda-4a1b-4f6b-8bf4-3c0147247059

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_22.hex_29.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_IsLocallyNoetherian
import Definitions.hex_cf.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FramedPointsLiftToLevelCover
import Theorems.hex_ae.hex_84.Thm_GlobalTheory_FrameLift_pt_eq
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
open TopologicalSpace
variable {A A₂ Y Y' Y₂ B : Scheme.{0}}
variable {L : LB A} {L₂ : LB A₂} {φ : A₂ ⟶ A}
namespace GlobalTheory.FrameLift
theorem _root_.solution (hL : L.IsLB) (hL₂ : L₂.IsLB) {w : LB.Iso L₂ (L.pull φ)} {q₂ : Y₂ ⟶ A₂} {q : Y ⟶ A}
    {p : Y₂ ⟶ Y} (hp : p ≫ q = q₂ ≫ φ) {n : Y ⟶ Y₂} (hn : n ≫ p = 𝟙 _) {b : Y ⟶ B} {b₂ : Y₂ ⟶ B} (hb : p ≫ b = b₂)
    (a : Γ(B, ⊤)) {s₂ s₂' : LB.Sec (LOne L₂ q₂)} {s s' : LB.Sec (LOne L q)} (H : Rel w p s₂ s) (H' : Rel w p s₂' s') :
    (∀ (Z : Scheme.{0}) (r : Z ⟶ Y₂) (z : Z) (j : L₂.ι), q₂ (r z) ∈ L₂.U j →
      sv s₂' r z j = gs (r ≫ b₂) z ⊤ a * sv s₂ r z j) ↔
    ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i : L.ι), q (r z) ∈ L.U i →
      sv s' r z i = gs (r ≫ b) z ⊤ a * sv s r z i := by
  constructor
  · intro K Z r z i hi
    obtain ⟨j, hj⟩ := exists_chart hL₂ (q₂ ((r ≫ n) z))
    have e₁ : (r ≫ n) ≫ p = r := by rw [Category.assoc, hn, Category.comp_id]
    have hi' : φ (q₂ ((r ≫ n) z)) ∈ L.U i :=
      (congrArg (· ∈ L.U i) (pt_eq hp ((r ≫ n) z))).mp ((congrArg (fun t => q t ∈ L.U i) (pt_eq e₁ z)).mpr hi)
    have a₁ := H Z (r ≫ n) z i j hi' hj
    have a₂ := H' Z (r ≫ n) z i j hi' hj
    rw [e₁] at a₁ a₂
    rw [a₁, a₂, K Z (r ≫ n) z j hj, ← hb, ← Category.assoc, e₁, mul_left_comm]
  · intro K Z r z j hj
    obtain ⟨i, hi⟩ := exists_chart hL (φ (q₂ (r z)))
    have := K Z (r ≫ p) z i ((congrArg (· ∈ L.U i) (pt_eq hp (r z))).mpr hi)
    rw [H Z r z i j hi hj, H' Z r z i j hi hj, mul_left_comm, Category.assoc, hb] at this
    exact (Units.mul_right_inj _).1 this
end GlobalTheory.FrameLift
