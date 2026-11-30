-- Prove2me | Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
-- name    : GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T13:28:56.083022+00:00
-- url     : https://prove2.me/theorems/e5e2f242-043f-5efb-a2bc-bf6ee1010c8f
-- title:
--   PRes Chi Index
-- statement:
--   Definitions and structural lemmas for PRes Chi Index, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PResChiIndex.lean

import Mathlib
import Definitions.hex_31.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsResChiIndex
import Definitions.hex_f4.hex_1d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResSymGram
import Definitions.hex_01.hex_eb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ResChiIndexLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace ResChiIndex
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
section Forms
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
end Forms
section Gram
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ]
end Gram
end
end ResChiIndex
end GroundTheory.Heights₂.Heights.HilbertSamuel


