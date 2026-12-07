-- Prove2me | Definitions.hex_61.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumOneParameterGeneratorCommutators
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilDatumOneParameterGeneratorCommutators
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:57:19.841339+00:00
-- url     : https://prove2.me/theorems/610b5942-0113-56bd-9f51-dcc7136bc0a2
-- title:
--   Exists Weil Datum One Parameter Generator Commutators
-- statement:
--   Definitions and structural lemmas for Exists Weil Datum One Parameter Generator Commutators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsWeilDatumOneParameterGeneratorCommutators.lean

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsWeilDatumGeneratorRealOneParamGroup
import Definitions.hex_f7.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeilRepresentationOneParameterGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.PlaceTensor.GenPair
open GlobalTheory.RealWeil GlobalTheory.Mem.Lift GlobalTheory.DefLift GlobalTheory.DefLift.Gen
open scoped Classical
variable {D : D7} {θ : InfFam D}
end GlobalTheory.PlaceTensor.GenPair
end


