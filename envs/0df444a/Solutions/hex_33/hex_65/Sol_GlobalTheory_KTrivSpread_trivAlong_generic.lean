-- Prove2me | solution 1 for GlobalTheory.KTrivSpread.trivAlong_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:05:58.192044+00:00
-- url     : https://prove2.me/submissions/882c10c6-8f7c-4caf-824a-124a77f67fb5

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAwaySurjective
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_b4.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsAffineOfQuasiAffine
import Definitions.hex_99.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernel
import Definitions.hex_7e.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivOfGeneric
import Definitions.hex_f2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_KTrivOfKTrivNonemptyOpenNormalCharZero
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.AbLaw GlobalTheory.UU
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KTrivSpread
variable {S S' : Scheme.{0}} {f : S' ⟶ S} {A : Over S} {A' : Over S'} [GrpObj A] [GrpObj A'] {φ : A'.left ⟶ A.left}
  {L : LB A.left}
variable [IsCommMonObj A] {R : Type} [CommRing R]
omit [IsCommMonObj A]
namespace GlobalTheory.KTrivSpread
theorem _root_.solution [IsDomain R] [IsIntegral S] (j : Sp R ⟶ S) [IsOpenImmersion j] (U : S.Opens)
    (hU : (U : Set S).Nonempty) (h : TrivAlong A L U.ι) (F : Type) [Field F] (ψ : R →+* F)
    (hψ : Function.Injective ψ) : TrivAlong A L (spMap ψ ≫ j) := by
  have hr : Set.range (spMap ψ ≫ j) ⊆ Set.range U.ι := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    obtain ⟨_, hz, z, rfl⟩ := nonempty_preirreducible_inter U.isOpen j.isOpenEmbedding.isOpen_range hU
      ⟨_, (⊥ : PrimeSpectrum R), rfl⟩
    have hs : spMap ψ y ⤳ z := by
      refine (PrimeSpectrum.le_iff_specializes _ _).1 fun r hr => ?_
      have h0 : ψ r = 0 := by
        by_contra h0
        exact y.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hr (Ne.isUnit h0))
      rw [hψ (h0.trans (map_zero ψ).symm)]
      exact zero_mem _
    exact (hs.map j.continuous).mem_open U.isOpen hz
  rw [← IsOpenImmersion.lift_fac U.ι _ hr]
  exact h.comp _
end GlobalTheory.KTrivSpread
