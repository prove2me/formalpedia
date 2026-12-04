-- Prove2me | Definitions.hex_a9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdResidueFunctionsHalfSumIdempotents
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdResidueFunctionsHalfSumIdempotents
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:48:39.575849+00:00
-- url     : https://prove2.me/theorems/a9f1bd31-f8ce-59c8-b89f-4d19bd3d8dad
-- title:
--   Prod Residue Functions Half Sum Idempotents
-- statement:
--   Definitions and structural lemmas for Prod Residue Functions Half Sum Idempotents, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProdResidueFunctionsHalfSumIdempotents.lean

import Mathlib
import Definitions.hex_38.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRedMap
import Definitions.hex_f3.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEqMulOfResSNeOne
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor GlobalTheory.StepVec
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
namespace GlobalTheory.StepVec
end GlobalTheory.StepVec


