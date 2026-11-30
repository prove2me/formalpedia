-- Prove2me | Definitions.hex_7c.hex_be.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfWeight
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_SigmaFiniteOfWeight
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-30T16:49:43.090474+00:00
-- url     : https://prove2.me/theorems/7cbee43b-7246-5461-bd12-4b03ec7d460e
-- title:
--   Sigma Finite Of Weight
-- statement:
--   Definitions and structural lemmas for Sigma Finite Of Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/FrobeniusCoefficientMemLp/SigmaFiniteAmplitudes/SigmaFiniteOfWeight.lean

import Definitions.hex_cb.hex_fb.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_SigmaFiniteAmplitudes_InPairOfStab
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal NNReal
namespace Formalism.MainNotions.S.Pv.AmpDDPf
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
section Gen
variable {Y : Type*} [MeasurableSpace Y]
end Gen
def mStab (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (q : PairSp k r × Mt k r) : PairSp k r :=
  stabAct γ (Matrix.of q.2) q.1
def qG (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (q : Mt k r × Mt k r) : Mt k r :=
  Matrix.of.symm (γ⁻¹ * Matrix.of q.2 * γ * Matrix.of q.1)
section Cell
variable (L : LocBessel k r) {μG : Measure (Mt k r)} {γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ}
  {μR νR : Measure (Mt k r)} {ν : Measure (PairSp k r)}
end Cell
end Formalism.MainNotions.S.Pv.AmpDDPf


