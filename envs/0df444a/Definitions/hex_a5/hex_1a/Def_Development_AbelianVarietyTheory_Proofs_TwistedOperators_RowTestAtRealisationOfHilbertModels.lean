-- Prove2me | Definitions.hex_a5.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestAtRealisationOfHilbertModels
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestAtRealisationOfHilbertModels
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:36:35.532858+00:00
-- url     : https://prove2.me/theorems/a51a5f94-0a63-52b0-8642-f8296fea79e9
-- title:
--   Row Test At Realisation Of Hilbert Models
-- statement:
--   Definitions and structural lemmas for Row Test At Realisation Of Hilbert Models, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RowTestAtRealisationOfHilbertModels.lean

import Mathlib
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_2d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestHilbertModelsOfChoiceClaimsStatement
import Definitions.hex_af.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestComplexSideOfHilbertModelsStatement
import Definitions.hex_e4.hex_db.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_FormulaAt
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Definitions.hex_52.hex_43.Def_Formalism_LocalToGlobal_IndefiniteReal_BaseLiftsPackageOfPrimitiveLinks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.RowClaim


