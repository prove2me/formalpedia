-- Prove2me | Definitions.hex_0c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPowFiniteTranslationStablePo
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitaryRealTraceBumpPowFiniteTranslationStablePo
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T12:43:50.463744+00:00
-- url     : https://prove2.me/theorems/0c879141-7a5d-59ef-95fe-0dacb8717ff8
-- title:
--   Unitary Real Trace Bump Pow Finite Translation Stable Po
-- statement:
--   Definitions and structural lemmas for Unitary Real Trace Bump Pow Finite Translation Stable Po, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitaryRealTraceBumpPowFiniteTranslationStablePo.lean

import Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
namespace GlobalTheory.KFinAvg.PeakPoly
def coord (n : ℕ) : Option ((Fin n × Fin n) × Bool) → Matrix (Fin n) (Fin n) ℂ → ℂ
  | none, _ => 1
  | some ((i, j), false), g => g i j
  | some ((i, j), true), g => star (g i j)
end GlobalTheory.KFinAvg.PeakPoly
namespace GlobalTheory.KFinAvg
open PeakPoly
end GlobalTheory.KFinAvg


