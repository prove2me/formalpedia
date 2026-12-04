-- Prove2me | Definitions.hex_42.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOrbitalIntegralStable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothCharacterOrbitalIntegralStable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T16:43:51.793643+00:00
-- url     : https://prove2.me/theorems/421d0654-887c-5167-9002-673212260b50
-- title:
--   Smooth Character Orbital Integral Stable
-- statement:
--   Definitions and structural lemmas for Smooth Character Orbital Integral Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothCharacterOrbitalIntegralStable.lean

import Mathlib
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_08.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LastColsVal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitFlip ValuativeRel
open scoped Matrix Topology
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
namespace GlobalTheory.FullRankCoinv.Average
end GlobalTheory.FullRankCoinv.Average


