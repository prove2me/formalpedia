-- Prove2me | Definitions.hex_32.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentFrobSolutionsCrisProof
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIndependentFrobSolutionsCrisProof
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T22:56:33.781916+00:00
-- url     : https://prove2.me/theorems/32ec1b12-9d04-5f20-9c48-910016bf25fd
-- title:
--   Exists Independent Frob Solutions Cris Proof
-- statement:
--   Definitions and structural lemmas for Exists Independent Frob Solutions Cris Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIndependentFrobSolutionsCrisProof.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_04.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltZerosUntiltFrobeniusDoubleSeriesStatement
import Definitions.hex_8d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsBcrisPlusSeriesWithThetaResiduesStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon GlobalTheory.PSer TensorProduct
open scoped Formalism.Per


