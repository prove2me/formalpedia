-- Prove2me | Definitions.hex_4c.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslates
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchwartzBruhatHalfSpanModulatedTranslates
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T08:17:13.598431+00:00
-- url     : https://prove2.me/theorems/4c4c5b8f-1046-5cdb-91e1-ab90c3a8fedb
-- title:
--   Schwartz Bruhat Half Span Modulated Translates
-- statement:
--   Definitions and structural lemmas for Schwartz Bruhat Half Span Modulated Translates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SchwartzBruhatHalfSpanModulatedTranslates.lean

import Mathlib
import Definitions.hex_a2.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictedTensorBasePointNormSq
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.RestrictedTensorSplitting GlobalTheory.PlaceTensor
open scoped TensorProduct ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HalfWaves
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum
variable {D : D7} {S T : HSp D}
end GlobalTheory.HalfWaves
namespace GlobalTheory.PlaceTensor
open GlobalTheory.PlaceModel GlobalTheory.PlaceDatum GlobalTheory.HalfWaves
end GlobalTheory.PlaceTensor
end


