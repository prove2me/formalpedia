-- Prove2me | Definitions.hex_91.hex_56.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_NumericSettingWithGapSatisfiable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T05:49:55.305947+00:00
-- url     : https://prove2.me/theorems/9156e584-702b-4e8d-a7ec-a6f65804204f
-- title:
--   Numeric Setting With Gap Satisfiable
-- statement:
--   Definitions and structural lemmas for Numeric Setting With Gap Satisfiable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/NonemptyParameterModels/NumericSettingWithGapSatisfiable.lean

import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.S.Inh
section obj
open Matrix Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
def invSqrtTwoComplex : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
def cayleyCoeffFirstDiagonal (k r : ℕ) (i : Fin (2 * r + k + 1)) : ℂ :=
  if i.val < r then invSqrtTwoComplex else if r + k < i.val then -invSqrtTwoComplex else 1
def cayleyCoeffSecondDiagonal (k r : ℕ) (i : Fin (2 * r + k + 1)) : ℂ :=
  if i.val < r then invSqrtTwoComplex else if r + k < i.val then invSqrtTwoComplex else 0
def obj_PU (k r : ℕ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ := fun i j =>
  (if j = i then cayleyCoeffFirstDiagonal k r i else 0) + (if i = sig k r j then cayleyCoeffSecondDiagonal k r i else 0)
def thresholdForNumericSetting (k r : ℕ) : ℕ := 2 * Formalism.MainNotions.CayleySignature.rk48 k r + 1801
def gapScaleForNumericSetting (k r : ℕ) (C : ℝ) : ℕ :=
  ⌈|C| * (Formalism.MainNotions.CayleySignature.rk48 k r : ℝ) ^ 3⌉₊ + 2 * (Formalism.MainNotions.CayleySignature.rk48 k r + (2 * r + 2) * thresholdForNumericSetting k r) ^ 3 + thresholdForNumericSetting k r + 4
def halfIntegerHighParameter (k : ℕ) : Fin k → ℝ := fun i => (k : ℝ) - (i.val : ℝ) + 1 / 2
def integerHighParameter (k : ℕ) : Fin (k - 1) → ℝ := fun i => (k : ℝ) - (i.val : ℝ)
def evenlySpacedLowParameter (k r : ℕ) (C : ℝ) : Fin (2 * r + 2) → ℝ := fun j => (j.val : ℝ) * (gapScaleForNumericSetting k r C : ℝ)
end obj
end Formalism.MainNotions.S.Inh


