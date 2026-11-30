-- Prove2me | Definitions.hex_a6.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoordinatesInverseFirstColumnInfiniteGL
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T09:22:54.115686+00:00
-- url     : https://prove2.me/theorems/a60c4b5f-afc9-4ca3-92eb-40ce4d6bd5c5
-- title:
--   Exists Coordinates Inverse First Column Infinite GL
-- statement:
--   Definitions and structural lemmas for Exists Coordinates Inverse First Column Infinite GL, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsCoordinatesInverseFirstColumnInfiniteGL.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_34.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CovolEqOfAedisjoint
import Definitions.hex_a3.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingCons
import Definitions.hex_b2.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralPiProdTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.OrbitTerm
noncomputable section
namespace GlobalTheory.FirstColumnCoord
variable {k : ℕ}
def blk (h : Matrix (Fin k) (Fin k) ℂ) (R : Fin k → ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  Matrix.of (Fin.cons (Fin.cons 1 R) (fun a' => Fin.cons 0 (h a')) : Fin (k + 1) → Fin (k + 1) → ℂ)
def xc (g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Fin (k + 1) → ℂ := fun a => g⁻¹ a 0
variable (s : (Fin (k + 1) → ℂ) → Fin (k + 1) → Fin (k + 1) → ℂ)
def mm (g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ :=
  g * Matrix.of (s (xc g))
def hL (g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun a b => mm s g a.succ b.succ
def TL (g : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) : Fin k → ℂ :=
  (fun b => mm s g 0 b.succ) ᵥ* (hL s g)⁻¹
variable {s} (hs : ∀ x, x ≠ 0 → (Matrix.of (s x)).det = 1 ∧ ∀ a, s x a 0 = x a)
section Meas
variable {X : Type} [MeasurableSpace X]
end Meas
end GlobalTheory.FirstColumnCoord


