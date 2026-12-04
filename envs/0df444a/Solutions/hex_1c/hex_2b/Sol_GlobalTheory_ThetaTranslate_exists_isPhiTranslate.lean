-- Prove2me | solution 1 for GlobalTheory.ThetaTranslate.exists_isPhiTranslate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:42:47.903066+00:00
-- url     : https://prove2.me/submissions/0b2966ea-3381-4d02-a93b-a805f7600bc6

import Mathlib
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_e0.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCommonField
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_c1.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstFamComponentsBasisExpansion
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_75.hex_be.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsGenOfSection
import Definitions.hex_ed.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ToFSurjectiveFractionRing
import Theorems.hex_87.hex_d5.Thm_GlobalTheory_ThetaTranslate_resF_surjective
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_42.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_phi
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f5.hex_a7.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_sec
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_6f.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sval_pullMulSec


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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace NumberField
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaTranslate
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.FieldBaseChange GlobalTheory.ConstFam GlobalTheory.ThetaScalar
variable {k : Type} [Field k] {D : DegPre k} {k₀ : Type} [Field k₀] [Algebra (FractionRing k) k₀]
namespace GlobalTheory.ThetaTranslate
theorem _root_.solution (hG : GlobalFnsSt) (hk₀ : Function.Surjective (toF (R := k) k₀)) {j : ℕ}
    (q : QkPt D k₀ j) {v : LB.Gen (LB.LinComb D.P.L (DegPre.lineφ D k₀ q.g.b) (DegPre.lineε j))} (hv : v.IsGen)
    (α : D.X) (s : SecBMod D j α) : ∃ t, IsPhiTranslate D k₀ j q v α s t := by
  obtain ⟨⟨u, hu, hc⟩, hval⟩ := gen_phi hG q v hv α
  obtain ⟨t, ht⟩ := exists_sec D.P.isLB (φ' := DegPre.famφ D k₀ (α + q.y)) (ε' := DegPre.famε j) (fun U _ h => by
      refine Eq.trans (prod_sum₂ (K := Fin 4) (K' := Fin 4 ⊕ Fin 4) (U := U) _
        (c := ∏ i, h ((DegPre.trPt D k₀ q.g.b).left ≫ DegPre.famφ D k₀ α i) ^ DegPre.famε j i) rfl
        (prod_sum₂ (K := Fin 4) (K' := Fin 4) (U := U) _
          (c := ∏ i, h (DegPre.famφ D k₀ (α + q.y) i) ^ DegPre.famε j i) rfl (prod_neg _ _ rfl))) ?_
      exact (mul_comm _ _).trans (inv_mul_cancel_right _ _))
    (pullMulSec (resF D k₀ j α s) (DegPre.trPt D k₀ q.g.b).left u hu)
  obtain ⟨t, rfl⟩ := resF_surjective hk₀ j (α + q.y) t
  refine ⟨t, fun u' hu' hc' => (secRel_iff D.P.isLB _ _ _ _ _ _ _ _ _ u').2 fun y J hJ => ?_⟩
  have e : val u' (𝟙 _) y J = val u (𝟙 _) y J :=
    (hval u' hu' hc' _ (𝟙 _) y J hJ).trans (hval u hu hc _ (𝟙 _) y J hJ).symm
  rw [e]
  exact (ht _ _ y J hJ).trans (sval_pullMulSec _ _ _ _ _ y hJ)
end GlobalTheory.ThetaTranslate
