-- Prove2me | solution 1 for GlobalTheory.FrameLift.scal_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:09:50.994595+00:00
-- url     : https://prove2.me/submissions/b3dc1709-d77b-4fd3-b383-a12d1f5002d5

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
import Theorems.hex_1c.hex_d4.Thm_GlobalTheory_FrameLift_mem_ch
import Theorems.hex_f5.hex_43.Thm_GlobalTheory_FrameLift_exists_const
import Theorems.hex_cf.hex_60.Thm_GlobalTheory_FrameLift_gs_lift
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.FrameLift
open TopologicalSpace
variable {A A₂ Y Y' Y₂ B : Scheme.{0}}
variable {L : LB A} {L₂ : LB A₂} {φ : A₂ ⟶ A}
namespace GlobalTheory.FrameLift
theorem _root_.solution {q : Y ⟶ A} (b : Y ⟶ B) (a : Γ(B, ⊤)) (s s' : LB.Sec (LOne L q)) :
    (∀ i : Fin 1 → L.ι, s'.f i =
      (Y.presheaf.map (homOfLE (le_top : (LOne L q).U i ≤ ⊤)).op).hom (b.appTop.hom a) * s.f i) ↔
    ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i : L.ι), q (r z) ∈ L.U i →
      sv s' r z i = gs (r ≫ b) z ⊤ a * sv s r z i := by
  have key : ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z) (i : L.ι), r z ∈ ch L q i →
      gs r z _ ((Y.presheaf.map (homOfLE (le_top : ch L q i ≤ ⊤)).op).hom (b.appTop.hom a) *
        s.f fun _ => i) = gs (r ≫ b) z ⊤ a * sv s r z i := fun Z r z i hz =>
    (gs_mul r z _ hz _ _).trans (congrArg (· * _) (gs_lift b a _ r z hz))
  constructor
  · intro H Z r z i hi
    exact (congrArg (gs r z _) (H (fun _ => i))).trans (key Z r z i (mem_ch.2 hi))
  · intro H i
    obtain ⟨i, rfl⟩ := exists_const i
    exact fn_ext fun y hy => (H _ _ y i (mem_ch.1 hy)).trans (key _ _ y i hy).symm
end GlobalTheory.FrameLift
