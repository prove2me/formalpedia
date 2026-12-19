-- Prove2me | Definitions.hex_8f.hex_05.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_FockAnisoFree
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_FockAnisoFree
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-19T07:05:26.916601+00:00
-- url     : https://prove2.me/theorems/8f058bc2-1c0f-53bd-9221-2c527448f2ac
-- title:
--   Fock Aniso Free
-- statement:
--   Definitions and structural lemmas for Fock Aniso Free, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/FockAnisoFree.lean

import Definitions.hex_ec.hex_ba.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_FockAnisoOfRanges
import Definitions.hex_e0.hex_6e.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_IntegralUnitCoefficients_CoefND
import Definitions.hex_cd.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelWeilDoubledSpaceOfStandardUnitary
import Definitions.hex_e1.hex_d7.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeil_ArchimedeanSiegelWeil_WeilSiegelFormula
import Definitions.hex_43.hex_4a.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SiegelFormulaSchwartz_SiegelFormulaThetaOfSchwartz
import Definitions.hex_54.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_WeilRepresentation_WeilTheta
import Theorems.hex_60.hex_be.Thm_GlobalTheory_BottomRallis_siegelWeilFockAniso_of_siegelWeilAnisotropic
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_EX_Pt_From_field
import Theorems.hex_97.hex_ac.Thm_GlobalTheory_FrameCmp_GeoCmp_field
import Theorems.hex_05.hex_95.Thm_GlobalTheory_FrameCmp_TraitCmp_field
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_StdUnn_sw_doubled_of_std
import Theorems.hex_dd.hex_4d.Thm_PositivityTheory_Rg_Wsf_weilSiegelFormula
import Theorems.hex_17.hex_87.Thm_PositivityTheory_SiegelWeilCoefficients_field
import Theorems.hex_70.hex_28.Thm_PositivityTheory_SiegelWeilFormulaUnitary_weilSiegelFormulaUnitary_of_two
import Theorems.hex_7a.hex_79.Thm_UpperTheory_Lit_Sw47_fa_of
import Theorems.hex_3c.hex_1e.Thm_UpperTheory_Lit_weilThetaConvergence

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.Lit.Sw47
theorem convergent : GlobalTheory.Published.SiegelWeilUnitaryConvergent := GlobalTheory.StdUnn.sw_doubled_of_std PositivityTheory.SiegelWeilCoefficients.field
theorem weilUnitary : GlobalTheory.Published.WeilSiegelFormulaUnitary :=
  PositivityTheory.SiegelWeilFormulaUnitary.weilSiegelFormulaUnitary_of_two UpperTheory.Lit.weilThetaConvergence PositivityTheory.Rg.Wsf.weilSiegelFormula
theorem fa : FA := fa_of convergent weilUnitary
theorem fockAniso_free (_ : GlobalTheory.Published.SiegelWeilAnisotropicUnitary) (D : Formalism.BasicNotions.D7) :
    GlobalTheory.BottomRallis.SiegelWeilFockAniso D := fa D
example : type_of% @fockAniso_free = type_of% @GlobalTheory.BottomRallis.siegelWeilFockAniso_of_siegelWeilAnisotropic := rfl
end UpperTheory.Lit.Sw47


