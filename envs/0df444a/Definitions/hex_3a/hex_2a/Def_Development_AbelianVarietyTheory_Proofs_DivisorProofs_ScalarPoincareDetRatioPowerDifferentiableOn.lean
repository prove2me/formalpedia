-- Prove2me | Definitions.hex_3a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerDifferentiableOn
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarPoincareDetRatioPowerDifferentiableOn
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T21:47:19.847538+00:00
-- url     : https://prove2.me/theorems/3a2abc01-ae4a-5663-900c-ce2e49d0d02a
-- title:
--   Scalar Poincare Det Ratio Power Differentiable On
-- statement:
--   Definitions and structural lemmas for Scalar Poincare Det Ratio Power Differentiable On, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarPoincareDetRatioPowerDifferentiableOn.lean

import Mathlib
import Definitions.hex_e3.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QSPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst GlobalTheory.ScalarPoin MeasureTheory
namespace GlobalTheory.ScalarPoin.Holo
open Matrix
open scoped ComplexOrder
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
end
end GlobalTheory.ScalarPoin.Holo


