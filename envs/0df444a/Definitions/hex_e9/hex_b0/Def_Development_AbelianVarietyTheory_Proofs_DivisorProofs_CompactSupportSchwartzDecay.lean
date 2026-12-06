-- Prove2me | Definitions.hex_e9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportSchwartzDecay
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSupportSchwartzDecay
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T21:13:14.837534+00:00
-- url     : https://prove2.me/theorems/e9b03b8f-2e6b-5916-8a9a-92823ca42662
-- title:
--   Compact Support Schwartz Decay
-- statement:
--   Definitions and structural lemmas for Compact Support Schwartz Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSupportSchwartzDecay.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_e9.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralBoundLtTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
namespace GlobalTheory.TateConvBasis
end GlobalTheory.TateConvBasis
namespace GlobalTheory.TateConvBasis
end GlobalTheory.TateConvBasis
end


