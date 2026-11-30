-- Prove2me | Definitions.hex_2c.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVanishingLocalProductDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothVanishingLocalProductDecomposition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:56:50.651054+00:00
-- url     : https://prove2.me/theorems/2ccf0378-9237-4766-9d0a-c597a5103f5b
-- title:
--   Smooth Vanishing Local Product Decomposition
-- statement:
--   Definitions and structural lemmas for Smooth Vanishing Local Product Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothVanishingLocalProductDecomposition.lean

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_01.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DBaseApply
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmoothVanishingHyperplaneFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Fibrewise
open scoped ContDiff
noncomputable section
namespace GlobalTheory.FibreHadamard
end GlobalTheory.FibreHadamard


