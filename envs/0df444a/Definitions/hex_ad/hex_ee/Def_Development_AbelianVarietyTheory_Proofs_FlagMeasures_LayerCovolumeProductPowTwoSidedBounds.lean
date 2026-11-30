-- Prove2me | Definitions.hex_ad.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LayerCovolumeProductPowTwoSidedBounds
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LayerCovolumeProductPowTwoSidedBounds
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:50:48.537686+00:00
-- url     : https://prove2.me/theorems/adeebbaa-cf67-5081-8c71-5e5f0cf61668
-- title:
--   Layer Covolume Product Pow Two Sided Bounds
-- statement:
--   Definitions and structural lemmas for Layer Covolume Product Pow Two Sided Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LayerCovolumeProductPowTwoSidedBounds.lean

import Mathlib
import Definitions.hex_07.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AtPBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory.DegVol.RefCov
namespace GlobalTheory.DegVol.RefCov
end GlobalTheory.DegVol.RefCov


