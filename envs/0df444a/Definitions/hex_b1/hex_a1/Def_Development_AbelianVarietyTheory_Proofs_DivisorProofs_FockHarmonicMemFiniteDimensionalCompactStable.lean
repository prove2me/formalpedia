-- Prove2me | Definitions.hex_b1.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicMemFiniteDimensionalCompactStable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicMemFiniteDimensionalCompactStable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T12:07:34.558046+00:00
-- url     : https://prove2.me/theorems/b1a160cd-ecd8-5238-8cf7-1426a9caf2a5
-- title:
--   Fock Harmonic Mem Finite Dimensional Compact Stable
-- statement:
--   Definitions and structural lemmas for Fock Harmonic Mem Finite Dimensional Compact Stable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockHarmonicMemFiniteDimensionalCompactStable.lean

import Mathlib
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.FockAlg.HarmStable MvPolynomial
namespace GlobalTheory.FockAlg.FinHarm
variable {σ : Type}
def lowDeg (σ : Type) (N : ℕ) : Submodule ℂ (MvPolynomial σ ℂ) :=
  ⨆ d : Fin (N + 1), homog σ d
instance [Finite σ] (N : ℕ) : FiniteDimensional ℂ (lowDeg σ N) := by
  haveI : ∀ d : ℕ, FiniteDimensional ℂ (homog σ d) := fun d =>
    Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  unfold lowDeg
  infer_instance
end GlobalTheory.FockAlg.FinHarm
namespace GlobalTheory.FockAlg
open FinHarm
end GlobalTheory.FockAlg


