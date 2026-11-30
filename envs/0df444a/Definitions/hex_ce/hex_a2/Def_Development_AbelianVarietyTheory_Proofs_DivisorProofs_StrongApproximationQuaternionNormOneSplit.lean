-- Prove2me | Definitions.hex_ce.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationQuaternionNormOneSplit
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationQuaternionNormOneSplit
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T02:05:15.91413+00:00
-- url     : https://prove2.me/theorems/cea222a2-cf31-56ab-95d9-b37565289a18
-- title:
--   Strong Approximation Quaternion Norm One Split
-- statement:
--   Definitions and structural lemmas for Strong Approximation Quaternion Norm One Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StrongApproximationQuaternionNormOneSplit.lean

import Mathlib
import Definitions.hex_a3.hex_60.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OneMemH0WeightZero
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_35.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneDivisionQuaternionStatement
import Definitions.hex_4a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuaternionNormOnePrescribedReAtIdempotentStatement
import Definitions.hex_53.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrongApproximationNormOneSplitQuaternionAlgebraStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.QSA GlobalTheory.Published
open Matrix
open scoped Quaternion Topology TensorProduct
namespace GlobalTheory.QSA
end GlobalTheory.QSA


