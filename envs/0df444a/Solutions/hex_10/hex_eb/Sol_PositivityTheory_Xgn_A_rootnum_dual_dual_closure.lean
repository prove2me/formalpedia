-- Prove2me | solution 1 for PositivityTheory.Xgn.A_rootnum_dual.dual_closure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T04:09:56.556843+00:00
-- url     : https://prove2.me/submissions/0dfea6b1-da9c-4801-af43-0c05b2f3961d

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_12.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PScalarQuotient
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChainStatement
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_5c.hex_72.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionStatement
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_8b.hex_f2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullPreserve
import Definitions.hex_43.hex_11.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlagframeDual
import Definitions.hex_74.hex_69.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XRootnumDual
import Theorems.hex_02.hex_ce.Thm_PositivityTheory_Xgn_A_rootnum_dual_exists_system
import Theorems.hex_f4.hex_ac.Thm_GroundTheory_Arith_SchemeCoh_CechOrdered_Supp_neg
import Theorems.hex_c8.hex_75.Thm_GroundTheory_Arith_Toric_LowerBound_neg
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_5c.hex_7c.Thm_GroundTheory_Global_Elliptic_ELL_map_smul
import Theorems.hex_42.hex_26.Thm_GroundTheory_Global_TransOver_neg
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_2b.hex_b3.Thm_GroundTheory_LocalField_FormalGroup_Hom_neg_apply
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_1a.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_add_3c6070472861
import Theorems.hex_a6.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_ZeroOrHomog_neg_80b7f9aa88b0
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_ee.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_zero_bab5d903878b
import Theorems.hex_d6.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_IsRatio_add_865ac952e76e
import Theorems.hex_e4.hex_70.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionSpanStep_mul_mem_323ba13dbf17
import Theorems.hex_26.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SpanStepHomog_mul_mem_3103602d55ab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_rootnum_dual
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {V V₁ : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
namespace PositivityTheory.Xgn.A_rootnum_dual
theorem _root_.solution (R R' : Subalgebra O Ω) (hR : ∀ a ∈ R, a ∈ R') {N : ℕ} (L : AddSubgroup V)
    (h : LocFree R N L) (β : V →ₗ[Ω] V₁ →ₗ[Ω] Ω) (hβ : Function.Bijective β.flip)
    (M : AddSubgroup V₁) (hM : ∀ w, w ∈ M ↔ ∀ v ∈ L, β v w ∈ R) (w : V₁) :
    w ∈ AddSubgroup.closure {v | ∃ a ∈ R', ∃ e ∈ M, v = a • e} ↔
      ∀ v ∈ AddSubgroup.closure {v | ∃ a ∈ R', ∃ e ∈ L, v = a • e}, β v w ∈ R' := by
  constructor
  · intro hw
    induction hw using AddSubgroup.closure_induction with
    | mem w hw =>
      obtain ⟨a, ha, e, he, rfl⟩ := hw
      intro v hv
      induction hv using AddSubgroup.closure_induction with
      | mem v hv =>
        obtain ⟨c, hc, y, hy, rfl⟩ := hv
        rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
        exact R'.mul_mem ha (R'.mul_mem hc (hR _ ((hM e).1 he y hy)))
      | zero => rw [map_zero, LinearMap.zero_apply]; exact R'.zero_mem
      | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply]; exact R'.add_mem hx hy
      | neg x _ hx => rw [map_neg, LinearMap.neg_apply]; exact R'.neg_mem hx
    | zero => intro v _; rw [map_zero]; exact R'.zero_mem
    | add x y _ _ hx hy => intro v hv; rw [map_add]; exact R'.add_mem (hx v hv) (hy v hv)
    | neg x _ hx => intro v hv; rw [map_neg]; exact R'.neg_mem (hx v hv)
  · intro hw
    obtain ⟨k, v, l, hv, hl, -, hs⟩ := exists_system R L h β hβ
    rw [← hs w]
    exact AddSubgroup.sum_mem _ fun i _ => AddSubgroup.subset_closure
      ⟨_, hw _ (AddSubgroup.subset_closure ⟨1, R'.one_mem, _, hv i, (one_smul _ _).symm⟩), _,
        (hM _).2 (hl i), rfl⟩
end PositivityTheory.Xgn.A_rootnum_dual
