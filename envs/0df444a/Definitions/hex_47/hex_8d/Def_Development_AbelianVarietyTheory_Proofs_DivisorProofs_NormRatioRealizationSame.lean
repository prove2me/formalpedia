-- Prove2me | Definitions.hex_47.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRatioRealizationSame
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRatioRealizationSame
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T03:06:31.803814+00:00
-- url     : https://prove2.me/theorems/478d15ab-4ed6-5dea-a69d-fb26f46d430b
-- title:
--   Norm Ratio Realization Same
-- statement:
--   Definitions and structural lemmas for Norm Ratio Realization Same, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormRatioRealizationSame.lean

import Mathlib
import Definitions.hex_ab.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInvOfRoot
import Definitions.hex_86.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeriesUnitOfReadInjScaleRootConjRootCoordRange
import Definitions.hex_fc.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReadInjective
import Definitions.hex_5b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleRootOfPrintStatement
import Definitions.hex_b6.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormRatioRealizationSameDualStatement
import Definitions.hex_1d.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordOfIndep
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open Formalism.IndefR.FWT GlobalTheory.BigTop GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies GlobalTheory.SeriesTie
open GlobalTheory.BigOn GlobalTheory.BigOn.Exp Formalism.L2.Theta GlobalTheory.ExportSeries
open scoped TensorProduct
namespace GlobalTheory.BigOn.Exp
end GlobalTheory.BigOn.Exp


