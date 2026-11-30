-- Prove2me | Definitions.hex_c2.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfRight
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T16:26:29.57689+00:00
-- url     : https://prove2.me/theorems/c26b2651-dd52-587a-b3c8-759985563e90
-- title:
--   Eq Zero Of Right
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EqZeroOfRight.lean

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open scoped ComplexConjugate ComplexOrder
namespace GlobalTheory.CompanionTheory.NonEll
variable {n : ℕ}
def formB (D : GL (Fin n) ℂ) (x y : Fin n → ℂ) : ℂ :=
  star x ⬝ᵥ ((D⁻¹ : GL (Fin n) ℂ).val *ᵥ y)
def nrmC (D : GL (Fin n) ℂ) : GL (Fin n) ℂ := D * thetaR (starRingEnd ℂ) n D
abbrev endN (D : GL (Fin n) ℂ) : Module.End ℂ (Fin n → ℂ) := Matrix.toLin' (nrmC D).val
def eigSum (D : GL (Fin n) ℂ) (P : ℂ → Prop) : Submodule ℂ (Fin n → ℂ) :=
  ⨆ μ : {μ : ℂ // P μ}, (endN D).eigenspace μ
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
end GlobalTheory.CompanionTheory.NonEll
end


