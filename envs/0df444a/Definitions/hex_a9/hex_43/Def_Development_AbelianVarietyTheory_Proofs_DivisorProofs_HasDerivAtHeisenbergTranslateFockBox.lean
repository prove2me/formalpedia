-- Prove2me | Definitions.hex_a9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtHeisenbergTranslateFockBox
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtHeisenbergTranslateFockBox
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-11T06:07:37.868413+00:00
-- url     : https://prove2.me/theorems/a943d1a5-c54a-5a2f-bad0-db9cddf4fa8e
-- title:
--   Has Deriv At Heisenberg Translate Fock Box
-- statement:
--   Definitions and structural lemmas for Has Deriv At Heisenberg Translate Fock Box, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasDerivAtHeisenbergTranslateFockBox.lean

import Mathlib
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_d6.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RouteDatumMemAlgebraicVectorsGridFrames
import Definitions.hex_1e.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtHeisenbergOpArchimedeanSumRealPlaces
import Definitions.hex_38.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceSecondPos
import Definitions.hex_e7.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockCreationPreservesFockVectorsTwoFrames
import Definitions.hex_b0.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFockPolynomialOperatorHeisenbergDerivative
import Definitions.hex_21.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergDerivativeFockVectorsUniformOperatorStatement
import Definitions.hex_79.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtThetaTransformHeisenbergRealLine
import Definitions.hex_52.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxPhaseMulBoxEqHeisenbergTranslatesStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames GlobalTheory.BigNZ GlobalTheory.AdelicU
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (spV spW spW₁ spV₁ Num IsTripleOf IsDatumA skewGram blkU conjU UB)
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep IsTriple UAt ratU mat Acts SInf)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
namespace GlobalTheory.RouteBoxDeriv
end GlobalTheory.RouteBoxDeriv


