-- Prove2me | solution 1 for GlobalTheory.ThetaCoset.exists_ne_zero_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T09:07:22.127367+00:00
-- url     : https://prove2.me/submissions/3c72b53d-e8bc-418e-b56b-722444e952ea

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_9e.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGeneratorNeZero
import Definitions.hex_cb.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsRingBaseChangeStatement
import Definitions.hex_75.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaCosetNonvanishingOfHasTh
import Theorems.hex_fc.hex_84.Thm_GlobalTheory_ThetaCoset_ne_zero_of_isGenSec
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaCoord_sv_act
import Theorems.hex_50.hex_9f.Thm_GlobalTheory_ThetaCoord_sv_mulPull
import Theorems.hex_37.hex_ba.Thm_GlobalTheory_ThetaCoord_sv_of_isValueAt
import Theorems.hex_bd.hex_b8.Thm_GlobalTheory_ThetaPtMove_sv_of_isValueAt
import Theorems.hex_00.hex_f2.Thm_GlobalTheory_UT_CoefBasic_pt_eq
import Theorems.hex_0d.hex_4e.Thm_GlobalTheory_UT_ExactTerm_exists_good_point
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_55.hex_05.Thm_P2M_GlobalTheory_FieldBaseChange_gs_zero__47fb152d3439
import Theorems.hex_18.hex_95.Thm_P2M_GlobalTheory_UT_ExactTerm_gs_zero__468200f368b6
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0a.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_e8.hex_0e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pt_eq
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart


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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ThetaCoset
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ThetaCoord GlobalTheory.CommPairing GlobalTheory.GlobalLift GlobalTheory.VVRank
variable {S : Scheme.{0}}
namespace GlobalTheory.ThetaCoset
theorem _root_.solution (h₁ : Laws) (h₂ : Laws2) (P : PolAV S) {K : Type} [Field K] [IsAlgClosed K]
    (x : Sp K ⟶ S) {k n : ℕ} (hn : 2 ≤ n) (hK : (n : K) ≠ 0) {I : Type} {y : I → (Over.mk x ⟶ P.A)}
    {v : I → Γ((Over.mk x).left, ⊤)} (H : IsThetaPtOver P k y v) (a : Over.mk x ⟶ P.A) :
    ∃ z : Over.mk x ⟶ P.A, z ^ n = 1 ∧ ∀ i, y i ^ k = a * z → v i ≠ 0 := by
  have hL := P.isLB
  obtain ⟨th, s₁, α, τ, U, s₂, w, u, hth, hα, hτ, hs₁, hU, hs₂, hw, hv⟩ := H
  obtain ⟨z, hz, hu⟩ := UT.ExactTerm.exists_good_point h₁.goodPt h₁.polBaseChange P x hn hK th
    (ne_zero_of_isGenSec h₂.secBaseChangeAny P x hth) a
  refine ⟨z, hz, fun i hi h₀ => ?_⟩
  let p : (Over.mk x).left := IsLocalRing.closedPoint K
  choose J hJ using fun χ : (Over.mk x).left ⟶ P.A.left => exists_chart hL (χ p)
  replace hJ : Good P.L p J := hJ
  have b₁ := sv_act (hU i).pt_eq (hs₂ i) (𝟙 _) hJ 1
  have b₂ := sv_mulPull hs₁ (𝟙 _) hJ (y i)
  have b₃ := sv_of_isValueAt (hw i) (𝟙 _) hJ
  rw [Category.id_comp, _root_.mul_one] at b₁
  rw [Category.id_comp] at b₃
  rw [hv, Units.mul_right_eq_zero] at h₀
  rw [b₃, b₂, hi, h₀, UT.ExactTerm.gs_zero' _ _ ⊤ trivial, MulZeroClass.zero_mul] at b₁
  exact ((Units.isUnit _).mul ((Units.isUnit _).mul (hu p J hJ))).ne_zero b₁.symm
end GlobalTheory.ThetaCoset
