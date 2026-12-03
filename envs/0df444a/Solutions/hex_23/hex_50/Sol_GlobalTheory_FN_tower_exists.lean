-- Prove2me | solution 1 for GlobalTheory.FN.tower_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:53:24.130258+00:00
-- url     : https://prove2.me/submissions/fbe184a1-3434-4ca2-8b1c-a623e678da13

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_12.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldNonemptyStatement
import Definitions.hex_00.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneGermRingHomAndRestrictStatement
import Definitions.hex_f5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MdifferentiableOfHasSomeLevelOverStatement
import Definitions.hex_77.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JTLevelOneStatement
import Definitions.hex_01.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldIsAlgebraicAdjoinJInvariantStatement
import Definitions.hex_27.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldConstAndQuotientStatement
import Definitions.hex_79.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldExpansionConvergesStatement
import Definitions.hex_c7.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldAnSlGermStatement
import Definitions.hex_c1.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldBoundedDenominatorsStatement
import Definitions.hex_95.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsJInvariantInModularFunctionFractionFieldStatement
import Definitions.hex_a9.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldExistsGammaLevelStatement
import Definitions.hex_bb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemModularFunctionFractionFieldOfQExpansionsStatement
import Definitions.hex_66.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ShimuraReciprocityModularFunctionFractionFieldStatement
import Definitions.hex_ee.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldSaturationStatement
import Definitions.hex_78.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldSlRightActionStatement
import Definitions.hex_68.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldExpUpperTriangularStatement
import Definitions.hex_1b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsModularFunctionTowerAlgebraicCoefficients
import Theorems.hex_49.hex_9f.Thm_GlobalTheory_FN_Sat_sat
import Theorems.hex_2b.hex_84.Thm_GlobalTheory_T_exists_jInvariant_in_modularFunctionFractionField
import Theorems.hex_8e.hex_4f.Thm_GlobalTheory_T_fractionField_exists_gamma_level
import Theorems.hex_38.hex_41.Thm_GlobalTheory_T_fractionField_isAlgebraic_adjoin_jInvariant
import Theorems.hex_5c.hex_58.Thm_GlobalTheory_T_lv_jT_one_and_jT_smul_eq
import Theorems.hex_e1.hex_19.Thm_GlobalTheory_T_mdifferentiable_of_hasSomeLevelOver
import Theorems.hex_fc.hex_99.Thm_GlobalTheory_T_mem_modularFunctionFractionField_of_qExpansions
import Theorems.hex_d0.hex_0b.Thm_GlobalTheory_T_modularFunctionFractionField_an_sl_germ
import Theorems.hex_76.hex_e0.Thm_GlobalTheory_T_modularFunctionFractionField_bounded_denominators
import Theorems.hex_cc.hex_61.Thm_GlobalTheory_T_modularFunctionFractionField_const_and_quotient
import Theorems.hex_6c.hex_4e.Thm_GlobalTheory_T_modularFunctionFractionField_exp_upperTriangular
import Theorems.hex_f2.hex_7d.Thm_GlobalTheory_T_modularFunctionFractionField_expansion_converges
import Theorems.hex_17.hex_57.Thm_GlobalTheory_T_modularFunctionFractionField_nonempty
import Theorems.hex_d0.hex_16.Thm_GlobalTheory_T_modularFunctionFractionField_saturation
import Theorems.hex_75.hex_65.Thm_GlobalTheory_T_modularFunctionFractionField_sl_rightAction
import Theorems.hex_5a.hex_8a.Thm_GlobalTheory_T_shimuraReciprocity_modularFunctionFractionField
import Theorems.hex_64.hex_7f.Thm_GlobalTheory_T_upperHalfPlane_germ_ringHom_and_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
open GlobalTheory GlobalTheory.FN
namespace GlobalTheory.FN
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ), ∃ T : Tower Ω ε, IsStd T := by
  intro Ω _ _ _ ε
  obtain ⟨T⟩ := GlobalTheory.T.modularFunctionFractionField_nonempty Ω ε
  obtain ⟨a, ha, hinv, h1, h2, h3⟩ := GlobalTheory.T.exists_jInvariant_in_modularFunctionFractionField Ω ε T
  have hgerm := GlobalTheory.T.upperHalfPlane_germ_ringHom_and_restrict
  have hj := GlobalTheory.T.lv_jT_one_and_jT_smul_eq
  have hhol : DifferentiableOn ℂ (up jT) Hs :=
    (hgerm.2.1 jT).1 (GlobalTheory.T.mdifferentiable_of_hasSomeLevelOver ⊤ jT ⟨1, 1, one_pos, (hj ⊤).1⟩)
  refine ⟨{ K := T.K, exp := T.exp, sl := T.sl, sl_one := (GlobalTheory.T.modularFunctionFractionField_sl_rightAction Ω ε T).1, sl_mul := (GlobalTheory.T.modularFunctionFractionField_sl_rightAction Ω ε T).2,
            gal := T.gal, gal_exp := T.gal_exp,
            an := T.an, an_c := (GlobalTheory.T.modularFunctionFractionField_const_and_quotient Ω ε T).1, an_sl := GlobalTheory.T.modularFunctionFractionField_an_sl_germ Ω ε T, an_mero := (GlobalTheory.T.modularFunctionFractionField_const_and_quotient Ω ε T).2,
            an_exp := fun f => (GlobalTheory.T.modularFunctionFractionField_expansion_converges Ω ε T f).2,
            level := GlobalTheory.T.fractionField_exists_gamma_level Ω ε T, exp_upper := GlobalTheory.T.modularFunctionFractionField_exp_upperTriangular Ω ε T, recip := GlobalTheory.T.shimuraReciprocity_modularFunctionFractionField Ω ε T,
            jK := T.io a, j_inv := hinv, j_exp := ⟨h1, h2, h3⟩,
            j_hol := ⟨up jT, by rw [T.an_io, ha]; rfl, hhol⟩,
            alg_j := GlobalTheory.T.fractionField_isAlgebraic_adjoin_jInvariant Ω ε T a ha, bdd := GlobalTheory.T.modularFunctionFractionField_bounded_denominators Ω ε T, sat := GlobalTheory.T.modularFunctionFractionField_saturation Ω ε T,
            mem_q := GlobalTheory.T.mem_modularFunctionFractionField_of_qExpansions Ω ε T }, ?_⟩
  show T.an (T.io a) = germ jT
  rw [T.an_io, ha]
end GlobalTheory.FN
