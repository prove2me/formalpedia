-- Prove2me | Definitions.hex_7c.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorBesselTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_TensorBesselTransfer
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:16:37.754+00:00
-- url     : https://prove2.me/theorems/7cf76ae8-6465-5526-b2f8-888703d5b147
-- title:
--   Tensor Bessel Transfer
-- statement:
--   Definitions and structural lemmas for Tensor Bessel Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/TensorBesselTransfer.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Matrix MeasureTheory Finset
open scoped InnerProductSpace ENNReal
namespace GlobalTheory
end GlobalTheory


