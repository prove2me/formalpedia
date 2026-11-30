-- Prove2me | Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatrixCoefficientSmoothDerivatives
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_MatrixCoefficientSmoothDerivatives
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:06:35.758962+00:00
-- url     : https://prove2.me/theorems/201c9f40-26b0-575c-b783-ed3346c21950
-- title:
--   Matrix Coefficient Smooth Derivatives
-- statement:
--   Definitions and structural lemmas for Matrix Coefficient Smooth Derivatives, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/MatrixCoefficientSmoothDerivatives.lean

import Mathlib
import Definitions.hex_cd.hex_92.Def_Development_AbelianVarietyTheory_Definitions_Jets_SideFam
import Definitions.hex_09.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Jets_SumIoPr
import Definitions.hex_7c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DiscreteSeriesUnitarySmoothBasic
import Definitions.hex_4a.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DerivedActionDiscreteSeriesProperties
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
namespace GlobalTheory.CoeffDeriv
open GlobalTheory.DerivedAction
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {ε : Fin (2 * r + k + 1) → Bool} {mu : Fin (2 * r + k + 1) → ℝ} {R : Rep k r}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
noncomputable def coefL (R : Rep k r) (x : R.H) (X : V) : R.H →L[ℝ] V :=
  ((innerSL ℂ x).smulRight X).restrictScalars ℝ
end GlobalTheory.CoeffDeriv


