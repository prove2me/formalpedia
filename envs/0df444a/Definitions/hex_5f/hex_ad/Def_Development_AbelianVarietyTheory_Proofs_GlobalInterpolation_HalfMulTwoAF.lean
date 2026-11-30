-- Prove2me | Definitions.hex_5f.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfMulTwoAF
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HalfMulTwoAF
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:23:05.214784+00:00
-- url     : https://prove2.me/theorems/5fada7ac-2074-5510-93ec-f9e041401cdd
-- title:
--   Half Mul Two AF
-- statement:
--   Definitions and structural lemmas for Half Mul Two AF, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HalfMulTwoAF.lean

import Definitions.hex_9a.hex_98.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DecayZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx GlobalTheory.SWQ
open scoped TensorProduct NNReal ENNReal
noncomputable section
namespace GlobalTheory.SWQ
variable {F : Type} [Field F] {N : ℕ}
namespace HeisenbergBilinear
section Forms
variable {R : Type} [CommRing R] [Algebra F R] (a : Fin N → F)
end Forms
variable [NumberField F]
end HeisenbergBilinear
end GlobalTheory.SWQ


