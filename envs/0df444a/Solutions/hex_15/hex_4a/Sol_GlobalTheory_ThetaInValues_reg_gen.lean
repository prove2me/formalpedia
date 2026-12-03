-- Prove2me | solution 1 for GlobalTheory.ThetaInValues.reg_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:07:06.19646+00:00
-- url     : https://prove2.me/submissions/6e3c5838-4c12-454a-85c9-a7c044bd2a5d

import Mathlib
import Definitions.hex_fb.hex_7c.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CharZeroOfIsPrimitiveRoot
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_13.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MulqLawsStatement
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_51.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEquivOfIsPushout
import Definitions.hex_d8.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPowerSectionOfChartFunctions
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex
noncomputable section
open GlobalTheory GlobalTheory.ThetaInValues
open ThetaCompare
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] {L : LB A.left} {T : Over S} {y : T.left}
  {J : (T.left ⟶ A.left) → L.ι}
namespace GlobalTheory.ThetaInValues
theorem _root_.solution (hL : L.IsLB) (hJ : Good L y J) {w} {F : (T ⟶ A) → (T.left.presheaf.stalk y)ˣ} (h : Reg L y J w F)
    (m m' : T ⊗ A ⟶ A) (a b : ℤ) (e : ∀ (U : Type) [CommGroup U] h, w U h = h m ^ a * h m' ^ b) :
    ∃ u : LB.Gen (LB.LinComb L (K := Fin 2) ![m.left, m'.left] ![a, b]), u.IsGen ∧
      ∀ x, val u (ptSecT A x).left y J = F x := by
  obtain ⟨K, _, φ, ε, u, hu, hw, hF⟩ := h
  obtain ⟨t, ht, hv⟩ := exists_gen hL (φ' := ![m.left, m'.left]) (ε' := ![a, b])
    (fun U _ h => (hw U h).trans ((e U _).trans (by rw [Fin.prod_univ_two]; rfl))) u hu
  exact ⟨t, ht, fun x => (hv _ _ y J hJ).trans (hF x)⟩
end GlobalTheory.ThetaInValues
