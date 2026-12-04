-- Prove2me | solution 1 for GlobalTheory.ThetaUnit.exists_isPullTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:33:41.638238+00:00
-- url     : https://prove2.me/submissions/3fccbcab-4894-4700-bbf8-e325ac181b75

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_7b.hex_67.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsExpandsAtOfIntegral
import Definitions.hex_44.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_ThetaUnit_exists_powerSection_of_chartFunctions
import Theorems.hex_3f.hex_e4.Thm_GlobalTheory_ThetaUnit_isPullTerm_iff
import Theorems.hex_61.hex_4c.Thm_GlobalTheory_IndivisibleSection_prod_fam_zero
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_ba.hex_a1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_pull_down
import Theorems.hex_7c.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_of
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
  NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.ThetaUnit
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.IndivisibleSection
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {B₀ : Scheme.{0}} {M₀ : LB B₀} {φ : D.P.A.left ⟶ B₀}
  {w : LB.Iso D.P.L (M₀.pull φ)} {th : M₀.Sec}
namespace GlobalTheory.ThetaUnit
theorem _root_.solution (hw : w.IsGen) (hM : M₀.IsLB) (th : M₀.Sec) : ∃ t, IsPullTerm D φ w th t := by
  obtain ⟨s, hs⟩ := sec_pull_down ((isGen_iff w).1 hw) hM D.P.isLB th
  obtain ⟨s', hs'⟩ := exists_powerSection_of_chartFunctions s
  obtain ⟨t, ht⟩ := exists_sec D.P.isLB (φ' := D.famφB 0) (ε' := DegPre.famε 1)
    (fun U _ h => by rw [prod_fam_zero]; simp) s'
  refine ⟨t, isPullTerm_iff.2 fun y J j₀ hJ hy => ?_⟩
  have e := hs _ (𝟙 _) y j₀ _ hy (hJ (𝟙 _))
  rw [Category.id_comp] at e
  rw [e, ht _ _ y J hJ, sval_of s' _ y J (fun _ => J (𝟙 _)) (fun _ => by rw [Category.id_comp]),
    hs' _ _ y _ (hJ (𝟙 _))]
end GlobalTheory.ThetaUnit
