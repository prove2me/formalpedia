-- Prove2me | solution 1 for GlobalTheory.UT.TxVal.genV_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:47:36.576052+00:00
-- url     : https://prove2.me/submissions/1d3588ee-a64b-43ee-982f-8bedd413b966

import Mathlib
import Definitions.hex_d3.hex_af.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenProd
import Definitions.hex_e7.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LiftOUnique
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTermsStatement
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsSymmetricFrameAndTerms
import Theorems.hex_a3.hex_77.Thm_GlobalTheory_UT_TxVal_cst_eq_hom
import Theorems.hex_b8.hex_8d.Thm_GlobalTheory_UT_TxVal_gs_iota
import Theorems.hex_18.hex_57.Thm_GlobalTheory_UT_TxVal_iota_inj
import Theorems.hex_ef.hex_75.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_TWM_v__r_66a2da83956f
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_ac.hex_9c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_invGen_isGen
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_5c.hex_4f.Thm_ReciprocityTheory_ChartRestriction_G_DVR_prod_neg
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.TxVal
open TWM TWO
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {ϖ : V} (hϖ : Irreducible ϖ)
  {F : Type} [Field F] [Algebra (FractionRing V) F] {v : AddValuation F (WithTop ℚ)} (hv : ValOver ϖ F v)
variable {hϖ hv} {X : Scheme.{0}} {L : LB X} {K K' : Type} [Fintype K] [Fintype K']
  {φ : K → ((TF (R := V) F).left ⟶ X)} {ε : K → ℤ} {φ' : K' → ((TF (R := V) F).left ⟶ X)} {ε' : K' → ℤ}
namespace GlobalTheory.UT.TxVal
theorem _root_.solution (hL : L.IsLB) (p : X ⟶ Spec (CommRingCat.of V)) [IsSeparated p] (hF : FormEq φ ε φ' ε')
    {t : LB.Gen (LB.LinComb L φ ε)} {t' : LB.Gen (LB.LinComb L φ' ε')}
    (hval : ∀ z J, Good L z J → val t (𝟙 _) z J = val t' (𝟙 _) z J) {r r' : ℚ}
    (h : GenV hϖ hv t r) (h' : GenV hϖ hv t' r') : r = r' := by
  obtain ⟨φ₀, e, t₀, g, x, vx, hx⟩ := h
  obtain ⟨φ₀', e', t₀', g', x', vx', hx'⟩ := h'
  have hF₀ : FormEq φ₀ ε φ₀' ε' := fun U _ k => by
    have hi := iota_inj hϖ hv p
    have := hF U (Function.extend (fun q : (TO hϖ hv).left ⟶ X => (ιS hϖ hv).left ≫ q) k 1)
    simpa only [e, e', hi.extend_apply] using this
  have hsurj : Function.Surjective (Scheme.Hom.appTop (𝟙 (TO hϖ hv).left)).hom := fun x => ⟨x, by simp⟩
  have hu := mulGen_isGen _ _ _ _ _ _ _ g (invGen_isGen _ _ _ _ g')
  have hf : ∀ (U : Type) [CommGroup U] (k : ((TO hϖ hv).left ⟶ X) → U),
      ∏ i, k (Sum.elim φ₀ φ₀' i) ^ Sum.elim ε (fun i => - ε' i) i = 1 := fun U _ k => by
    refine (prod_sum₂ (K := K) (K' := K') (U := U) _ (hF₀ U k) (prod_neg _ _ rfl)).trans (mul_inv_cancel _)
  obtain ⟨a, ha⟩ := H1.exists_const L hL (𝟙 _) hsurj _ hu hf
  obtain ⟨a', ha'⟩ := H1.exists_const L hL (𝟙 _) hsurj _ (invGen_isGen _ _ _ _ hu)
    (fun U _ k => (prod_neg _ _ (hf U k)).trans inv_one)
  let z₀ : (TF (R := V) F).left := (default : Spec (CommRingCat.of F))
  choose J hJ using fun χ : (TF (R := V) F).left ⟶ X => exists_chart hL (χ z₀)
  have hG : Good L z₀ J := hJ
  have h₁ := ha _ (ιS hϖ hv).left z₀ J hG
  have h₂ := ha' _ (ιS hϖ hv).left z₀ J hG
  rw [gs_iota] at h₁ h₂
  have hinj : Function.Injective (cstHom (V := V) z₀) := (cstHom (V := V) z₀).injective
  have k2 : ιr (v := v) a * ιr (v := v) a' = 1 := by
    apply hinj
    rw [map_mul, map_one, ← h₁, ← h₂, val_inv, ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have va : v (ιr (v := v) a) = 0 := by
    have e : v (ιr (v := v) a) + v (ιr (v := v) a') = 0 := by rw [← AddValuation.map_mul, k2, AddValuation.map_one]
    exact le_antisymm (le_zero_of_add_eq_zero_nonneg e (v_ιr a')) (v_ιr a)
  have k1 : x * ιr (v := v) a = x' := by
    apply hinj
    have e₁ := hx z₀ J hG
    have e₂ := hx' z₀ J hG
    rw [hval z₀ J hG, e₂, cst_eq_hom, cst_eq_hom] at e₁
    rw [val_mul hG, val_inv] at h₁
    apply (val t₀' (ιS hϖ hv).left z₀ J).isUnit.mul_right_cancel
    rw [map_mul, ← h₁, e₁, _root_.mul_assoc, ← Units.val_mul, inv_mul_cancel_right]
  have k3 := congrArg v k1
  rw [AddValuation.map_mul, va, vx, vx', add_zero] at k3
  exact_mod_cast k3
end GlobalTheory.UT.TxVal
