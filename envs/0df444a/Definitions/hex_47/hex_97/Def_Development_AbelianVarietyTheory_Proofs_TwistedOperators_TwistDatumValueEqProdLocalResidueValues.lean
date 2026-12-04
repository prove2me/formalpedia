-- Prove2me | Definitions.hex_47.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistDatumValueEqProdLocalResidueValues
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TwistDatumValueEqProdLocalResidueValues
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:47:52.755268+00:00
-- url     : https://prove2.me/theorems/47979c6d-0ceb-56bc-8c5f-6497fb677251
-- title:
--   Twist Datum Value Eq Prod Local Residue Values
-- statement:
--   Definitions and structural lemmas for Twist Datum Value Eq Prod Local Residue Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TwistDatumValueEqProdLocalResidueValues.lean

import Mathlib
import Definitions.hex_38.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsRedMap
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
namespace GlobalTheory.StepVec
end GlobalTheory.StepVec


