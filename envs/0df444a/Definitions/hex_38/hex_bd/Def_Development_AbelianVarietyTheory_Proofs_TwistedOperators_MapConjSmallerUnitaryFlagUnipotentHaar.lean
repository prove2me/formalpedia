-- Prove2me | Definitions.hex_38.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapConjSmallerUnitaryFlagUnipotentHaar
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapConjSmallerUnitaryFlagUnipotentHaar
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-08T03:06:29.302484+00:00
-- url     : https://prove2.me/theorems/38bdb7fb-65e4-53e9-8856-5686ccb15293
-- title:
--   Map Conj Smaller Unitary Flag Unipotent Haar
-- statement:
--   Definitions and structural lemmas for Map Conj Smaller Unitary Flag Unipotent Haar, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MapConjSmallerUnitaryFlagUnipotentHaar.lean

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_bc.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsClosedNFlag
import Definitions.hex_66.hex_18.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapMulMtEq
import Definitions.hex_0a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HaarCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.FlagModulus
variable {D : D7} {S S₀ : HSp D} {ρ : ℕ}
end GlobalTheory.FlagModulus
end


