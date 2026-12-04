-- Prove2me | Definitions.hex_69.hex_bf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimBdPf
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:33:16.629885+00:00
-- url     : https://prove2.me/theorems/69bf25ba-aa7e-555b-9f6a-9aa57626ac37
-- title:
--   Cut Lim Bd Pf
-- statement:
--   Definitions and structural lemmas for Cut Lim Bd Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutLimBdPf.lean

import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
open scoped ComplexConjugate
noncomputable section
def LetPt (Y : Finset ℝ) (y : ℝ) : Prop := y ∈ Y ∨ y - 1 ∈ Y
section tools
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end tools
section betaT
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wq]
variable [FiniteDimensional ℂ Wp]
end betaT
section place
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
def EigStr (p : KB.Pl P Wp Wq) (nn : ℝ → ℝ) (F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ) : Prop :=
  ∃ (A : ℝ) (n : ℕ) (h : Fin n → B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (ev : Fin n → ℝ → ℂ),
    B.AB P.k P.r ≤ A ∧ (∀ i, B.CkOn ⊤ (B.GV P.k P.r) (h i)) ∧ (∀ i, B.InCC A 5 (h i)) ∧
    (∀ g ∈ B.GV P.k P.r, F g = ∑ i, h i g) ∧
    (∀ i y, LetPt Y y → ∀ g ∈ B.GV P.k P.r, Q.CV P.k P.r (y : ℂ) (h i) g = ev i y • h i g) ∧
    (∀ i y, LetPt Y y → ‖ev i y‖ ≤ nn y) ∧
    (∀ i j, i ≠ j → B.beta p.T.base (h i) (h j) = 0)
end place
end
end Formalism.FourierDecayAlt.P.CutBP


