-- Prove2me | Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineGramCurvatureFormula
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T12:53:43.896129+00:00
-- url     : https://prove2.me/theorems/886eeda1-c470-53d0-a51f-811911a8f61c
-- title:
--   Line Gram Curvature Formula
-- statement:
--   Definitions and structural lemmas for Line Gram Curvature Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineGramCurvatureFormula.lean

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate Filter Topology GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.CholFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {n : Type*} [Fintype n] [DecidableEq n]
def cholB (P : E → Matrix n n ℂ) (x η : E) : Matrix n n ℂ := mdbar P x η * (P x)⁻¹
def cholC (P : E → Matrix n n ℂ) (x ξ : E) : Matrix n n ℂ := (cholB P x ξ)ᴴ
def cholX (P : E → Matrix n n ℂ) (y ξ η : E) : Matrix n n ℂ :=
  cholB P y η * cholC P y ξ - cholC P y ξ * cholB P y η - mdbar (fun x => cholC P x ξ) y η
    - mdel (fun x => cholB P x η) y ξ
end GlobalTheory.CholFrame
namespace GlobalTheory.CholFrame
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {n : Type*} [Fintype n] [DecidableEq n]
end GlobalTheory.CholFrame
namespace GlobalTheory.CholFrame
end GlobalTheory.CholFrame
namespace GlobalTheory.GradedLine
open GlobalTheory.CholFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}
end GlobalTheory.GradedLine
namespace GlobalTheory.GradedLine
open GlobalTheory.CholFrame
end GlobalTheory.GradedLine
namespace GlobalTheory.GradedLine
open GlobalTheory.CholFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}
end GlobalTheory.GradedLine
namespace GlobalTheory.GradedLine
open GlobalTheory.CholFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}
end GlobalTheory.GradedLine
namespace GlobalTheory.GradedLine
open GlobalTheory.CholFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ} {U : Set (ι → ℂ)}
  {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ} {Y : Set E} {π : E → ι → ℂ}
  {A e : E → Matrix (Fin n) (Fin n) ℂ}
end GlobalTheory.GradedLine


