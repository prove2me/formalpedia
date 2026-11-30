-- Prove2me | Definitions.hex_db.hex_18.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ConjDiEqSelf
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_ConjDiEqSelf
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T21:18:04.973586+00:00
-- url     : https://prove2.me/theorems/db18cb63-6c40-5281-85d6-8c5d82f8885a
-- title:
--   Conj Di Eq Self
-- statement:
--   Definitions and structural lemmas for Conj Di Eq Self, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/ConjDiEqSelf.lean

import Mathlib
import Definitions.hex_e6.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_FramesTurn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace Formalism.L2.SG.Pf.Carrier.CarPinTor
open Formalism.MainNotions.S.Pv.Frames
variable {k r : ℕ}
def dD (k r : ℕ) (δ : ℝ) (i : Fin (2 * r + k + 1)) : ℂ :=
  if i.val < r then ((δ ^ (r - i.val) : ℝ) : ℂ)
  else if r + k < i.val then (((δ ^ (r - (2 * r + k - i.val)))⁻¹ : ℝ) : ℂ) else 1
def tD (k r : ℕ) (δ : ℝ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ := Matrix.diagonal (dD k r δ)
def tDi (k r : ℕ) (δ : ℝ) : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ :=
  Matrix.diagonal fun i => (dD k r δ i)⁻¹
variable {δ : ℝ}
end Formalism.L2.SG.Pf.Carrier.CarPinTor


