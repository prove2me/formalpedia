-- Prove2me | Definitions.hex_e1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCh2DegOrthSumOfExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCh2DegOrthSumOfExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T18:46:40.307387+00:00
-- url     : https://prove2.me/theorems/e164c720-a428-5182-9c41-871a2a73b97c
-- title:
--   Is Ch2 Deg Orth Sum Of Exists
-- statement:
--   Definitions and structural lemmas for Is Ch2 Deg Orth Sum Of Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCh2DegOrthSumOfExists.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompatStatement
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometricStatement
import Definitions.hex_9b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSumPullbackIsometricStatement
import Theorems.hex_94.hex_70.Thm_GlobalTheory_AbLaw_SecOn_finite
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_43.hex_58.Thm_GlobalTheory_CurveDegreesCompare_residueDegree_comp
import Theorems.hex_b5.hex_71.Thm_GlobalTheory_Descent_finite
import Theorems.hex_66.hex_fa.Thm_GlobalTheory_ExactSeq_finite
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_d9.hex_63.Thm_GlobalTheory_IsQuasiRegularSeq_comp_equiv
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_95.hex_9f.Thm_GlobalTheory_Published_SemiAbelianHomExtension_generic
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d3.hex_86.Thm_GlobalTheory_SheafPull_HigherDirectImagesVanish_shortExact
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_dc.hex_47.Thm_GlobalTheory_VB_IsFrame_comp_equiv
import Theorems.hex_a2.hex_1b.Thm_GlobalTheory_VB_IsFrame_map_iso
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
namespace GlobalTheory.SecondChernDegreeSum
open Limits VMetric
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
section Seq
open VBExt HermFrame Filter Topology
open GlobalTheory.Twist (resM app_resM)
open scoped ComplexOrder
variable {S S' : ShortComplex X.Modules} {T : X.Modules} {r m s : ℕ}
  {u₁ : S'.X₁ ⟶ S.X₁} {u₂ : S'.X₂ ⟶ S.X₂} {v : T ⟶ S.X₁}
noncomputable def sumChart [IsIso (biprod.desc u₁ v)] (φ : S'.X₃ ≅ S.X₃)
    (hφ : S'.g ≫ φ.hom = u₂ ≫ S.g) (a : AdaptedChart S' r s) (f : Fin m → Γ(T, a.U))
    (hf : IsFrame f) : AdaptedChart S (r + m) s where
  U := a.U
  e := Sum.elim (fun i => u₁.app a.U (a.e i)) (fun j => v.app a.U (f j)) ∘ finSumFinEquiv.symm
  t j := u₂.app a.U (a.t j)
  he := by
    refine IsFrame.comp_equiv ?_ _
    have h := (isFrame_sumElim (ShortComplex.Splitting.ofHasBinaryBiproduct S'.X₁ T).shortExact
      a.he (t := fun j => (biprod.inr : T ⟶ S'.X₁ ⊞ T).app a.U (f j)) (by
        convert hf using 2 with j
        exact congr(($(biprod.inr_snd (X := S'.X₁) (Y := T))).app a.U (f j)))).map_iso
      (biprod.desc u₁ v)
    convert h using 2 with i
    rcases i with i | j
    · exact congr(($(biprod.inl_desc u₁ v)).app a.U (a.e i)).symm
    · exact congr(($(biprod.inr_desc u₁ v)).app a.U (f j)).symm
  ht := by
    convert a.ht.map_iso φ.hom using 2 with j
    exact congr(($hφ).app a.U (a.t j)).symm
end Seq
section Sum
variable {E₁ E₂ : X.Modules} {r s : ℕ} (g₁ : VMetric p E₁ r) (g₂ : VMetric p E₂ s)
variable {g₁ g₂} (G₁ : g₁.IsCInf) (G₂ : g₂.IsCInf) (fl₁ : Vert.Flag E₁ r) (fl₂ : Vert.Flag E₂ s)
end Sum
noncomputable def compCover [IsIntegral X] (C : RegCover p) (D : RegCover (C.ρ ≫ p)) : RegCover p where
  Y := D.Y
  ρ := D.ρ ≫ C.ρ
  reg := (Category.assoc D.ρ C.ρ p).symm ▸ D.reg
  generic := by
    rw [Scheme.Hom.comp_apply]
    exact (congrArg C.ρ D.generic).trans C.generic
  finite := by
    rw [CurveDegreesCompare.residueDegree_comp]
    exact mul_ne_zero ((congrArg C.ρ.residueDegree D.generic).trans_ne C.finite) D.finite
end GlobalTheory.SecondChernDegreeSum


