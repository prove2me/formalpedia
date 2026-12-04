-- Prove2me | Definitions.hex_da.hex_b4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIsotropicFlagLinesUnitaryTwoTwo
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsIsotropicFlagLinesUnitaryTwoTwo
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T21:32:55.735459+00:00
-- url     : https://prove2.me/theorems/dab4ce18-707d-5204-87a2-6cf81b39dabf
-- title:
--   Is Isotropic Flag Lines Unitary Two Two
-- statement:
--   Definitions and structural lemmas for Is Isotropic Flag Lines Unitary Two Two, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/IsIsotropicFlagLinesUnitaryTwoTwo.lean

import Mathlib
import Definitions.hex_15.hex_c4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ComplexPrincipalSeriesIrreducible
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd
open GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
namespace GlobalTheory.Published.ComplexSeries
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
def W4' : Flag 4 2 := ![⊥, Submodule.span ℂ {![1, 0, 1, 0]}, LinearMap.range emb]
end GlobalTheory.Published.ComplexSeries
end


