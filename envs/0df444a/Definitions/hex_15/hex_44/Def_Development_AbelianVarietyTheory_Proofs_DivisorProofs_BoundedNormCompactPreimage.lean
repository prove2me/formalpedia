-- Prove2me | Definitions.hex_15.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimage
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimage
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T22:41:18.917416+00:00
-- url     : https://prove2.me/theorems/1544c3b3-eafe-5dd5-a786-701054858fb5
-- title:
--   Bounded Norm Compact Preimage
-- statement:
--   Definitions and structural lemmas for Bounded Norm Compact Preimage, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedNormCompactPreimage.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_22.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
namespace GlobalTheory.AdeleBoundedCompact
end GlobalTheory.AdeleBoundedCompact


