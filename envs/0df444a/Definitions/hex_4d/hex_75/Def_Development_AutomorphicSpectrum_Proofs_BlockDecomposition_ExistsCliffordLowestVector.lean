-- Prove2me | Definitions.hex_4d.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVector
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCliffordLowestVector
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T18:07:56.628375+00:00
-- url     : https://prove2.me/theorems/4d75d17d-5cfe-5f42-b490-74a2d6ee52dc
-- title:
--   Exists Clifford Lowest Vector
-- statement:
--   Definitions and structural lemmas for Exists Clifford Lowest Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCliffordLowestVector.lean

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace Kronecker
namespace GlobalTheory.CompanionTheory.CliffModel
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
def IsCAR {M ι : Type} [DecidableEq M] [Fintype ι] [DecidableEq ι] (A : M → Matrix ι ι ℂ) : Prop :=
  (∀ p r, A p * A r + A r * A p = 0) ∧
    ∀ p r, A p * (A r)ᴴ + (A r)ᴴ * A p = if p = r then 1 else 0
def annM : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
def parM : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
def vacM : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
def coefA {n : ℕ} (s : ℂ) (a b : Fin n) : ℂ := if a < b then 0 else if b < a then s else 1
def coefC {n : ℕ} (s : ℂ) (a b : Fin n) : ℂ := if a < b then s else if b < a then 0 else 1
def modeOf {n : ℕ} (a b : Fin n) : Fin n × Fin n := (min a b, max a b)
end GlobalTheory.CompanionTheory.CliffModel


