-- Prove2me | Definitions.hex_7a.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_NeZeroOfFinprod
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_NeZeroOfFinprod
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-19T00:48:39.01952+00:00
-- url     : https://prove2.me/theorems/7ab145a8-fcb6-5d92-8c76-dcefaa340337
-- title:
--   Ne Zero Of Finprod
-- statement:
--   Definitions and structural lemmas for Ne Zero Of Finprod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/WeightRankUnits/NeZeroOfFinprod.lean

import Definitions.hex_9a.hex_e6.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_DeltaProdAlt
import Definitions.hex_06.hex_b1.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_RealProdS
import Definitions.hex_c8.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_TraceFormula_GlobalTraceComparison_StableBlock
import Definitions.hex_f2.hex_1e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_TermId
import Definitions.hex_ca.hex_3d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_WeightRankUnits_TsupportUnit2
import Definitions.hex_37.hex_28.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_IsTransl
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


