-- Prove2me | solution 1 for GlobalTheory.KerFlatP.exists_closed_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T00:36:03.546348+00:00
-- url     : https://prove2.me/submissions/5c550302-2480-452d-b68d-1eb1ca5eb5aa

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_60.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelOfLineBundleFiniteFlatSubgroupScheme
import Definitions.hex_71.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProductPrincipallyPolarisedAbelianScheme
import Definitions.hex_30.hex_68.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KernelOfAmpleBundleFiniteFlatOfLaws
import Definitions.hex_3c.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsClosedSubschemeTranslationKernelStatement
import Definitions.hex_12.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_InKIffTrivialTwist
import Definitions.hex_3d.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialEvaluationsOfMemKernelSymmetricPairStatement
import Definitions.hex_e0.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelLiftOneOfAxisTrivialBundleStatement
import Definitions.hex_b3.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemKernelDiagonalRestrictionOfSymmetricTrivialStatement
import Definitions.hex_19.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatOfFiniteRetractOfFiniteFlatStatement
import Definitions.hex_de.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteFlatKernelSymmetricBirigidifiedBundle
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_bc.hex_c1.Thm_GlobalTheory_T_exists_closed_subscheme_translation_kernel
import Theorems.hex_48.hex_59.Thm_GlobalTheory_UU_TrivTwist_inK_iff_trivial_twist
import Theorems.hex_cc.hex_e8.Thm_GlobalTheory_UU_inK_iff_memKL
import Theorems.hex_1c.hex_b3.Thm_GlobalTheory_WtTower_isProjBy_of_relAmple
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ec.hex_9f.Thm_GlobalTheory_globalFns_holds
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory.AbDual GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.KerFlatP
namespace GlobalTheory.KerFlatP
theorem _root_.solution : ∀ (R : Type) [CommRing R] (B : Over (Sp R)) [GrpObj B], IsAbelianScheme B →
    ∀ N : LB B.left, N.IsLB → Out.RelAmple B N → ∀ M : LB B.left, M.IsLB →
    ∃ (H : Over (Sp R)) (j : H ⟶ B), IsClosedImmersion j.left ∧
      ∀ (T : Over (Sp R)) (x : T ⟶ B), GlobalTheory.MemKL B M x ↔ ∃ z : T ⟶ H, z ≫ j = x := by
  intro R _ B _ hB N hN hamp M hM
  have hG : Out.GlobalFnsSt := GlobalTheory.globalFns_holds
  have hP : IsProjBy B.hom := GlobalTheory.WtTower.isProjBy_of_relAmple B hN hamp
  obtain ⟨h0, -, h2⟩ := GlobalTheory.UU.TrivTwist.inK_iff_trivial_twist _ B M hM
  obtain ⟨H, j, hj, hrep⟩ := GlobalTheory.T.exists_closed_subscheme_translation_kernel hG R B hB hP M (AbLaw.pw M 0) hM h0
  refine ⟨H, j, hj, fun T x => ?_⟩
  rw [← GlobalTheory.UU.inK_iff_memKL, h2 _ rfl T x]
  exact hrep T x
end GlobalTheory.KerFlatP
