-- Prove2me | Definitions.hex_fd.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHermitianFormUnitaryChartSection
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexHermitianFormUnitaryChartSection
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:00:47.827613+00:00
-- url     : https://prove2.me/theorems/fdedfa73-c75d-4672-8200-0e463d9bf081
-- title:
--   Complex Hermitian Form Unitary Chart Section
-- statement:
--   Definitions and structural lemmas for Complex Hermitian Form Unitary Chart Section, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ComplexHermitianFormUnitaryChartSection.lean

import Mathlib
import Definitions.hex_2c.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDomOfOrth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates GlobalTheory.SUVol GlobalTheory.RiemConst GlobalTheory.SUChartSection
open scoped ComplexConjugate ContDiff
noncomputable section
namespace GlobalTheory.SUChartSection
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end GlobalTheory.SUChartSection


