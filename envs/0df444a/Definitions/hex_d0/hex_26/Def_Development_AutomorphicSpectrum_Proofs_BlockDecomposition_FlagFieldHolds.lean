-- Prove2me | Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T11:54:53.450948+00:00
-- url     : https://prove2.me/theorems/d0268cef-95d0-5b11-a798-98ad18daa032
-- title:
--   Flag Field Holds
-- statement:
--   Definitions and structural lemmas for Flag Field Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FlagFieldHolds.lean

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff ComplexConjugate ComplexOrder
namespace GlobalTheory.CompanionTheory.FlagHerm
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
def im (x : Mat n) (U : Set (Fin n → ℂ)) : Set (Fin n → ℂ) := (fun v => x *ᵥ v) '' U
structure IsPr (P : Mat n) (U : Set (Fin n → ℂ)) : Prop where
  herm : Pᴴ = P
  idem : P * P = P
  mem : ∀ v, v ∈ U ↔ P *ᵥ v = v
def Cm (Q x : Mat n) : Mat n := (x⁻¹ * Q)ᴴ * (x⁻¹ * Q) + (1 - Q)
def prF (Q x : Mat n) : Mat n := (x⁻¹ * Q) * (Cm Q x)⁻¹ * (x⁻¹ * Q)ᴴ
end GlobalTheory.CompanionTheory.FlagHerm


