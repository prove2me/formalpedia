-- Prove2me | Definitions.hex_df.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedMatrixIntegralCompLinearEquivDet
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedMatrixIntegralCompLinearEquivDet
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:00:09.782297+00:00
-- url     : https://prove2.me/theorems/df1f7bf5-6643-5aa8-aee1-57e03e1a0cf9
-- title:
--   Normalised Matrix Integral Comp Linear Equiv Det
-- statement:
--   Definitions and structural lemmas for Normalised Matrix Integral Comp Linear Equiv Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormalisedMatrixIntegralCompLinearEquivDet.lean

import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Definitions.hex_60.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarIntegralNormalizedOpenCompactEqIntegralDivStatement
import Definitions.hex_e3.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdicCompletionDistribHaarCharEqAbsHalfSqStatement
import Definitions.hex_93.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompLinearMapMatrixNonarchLocalFieldStatement
import Definitions.hex_9d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenCompactIntegralMatrixAddSubgroupStatement
import Definitions.hex_a1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompLinearAutLocallyConstantCompactSupportMatrixStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open MeasureTheory


