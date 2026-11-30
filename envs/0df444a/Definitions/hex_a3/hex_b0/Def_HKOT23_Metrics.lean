-- Prove2me | Definitions.hex_a3.hex_b0.Def_HKOT23_Metrics
-- name    : HKOT23_Metrics
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-27T11:09:07.65984+00:00
-- url     : https://prove2.me/theorems/a3b09d55-ecb4-434e-bcd5-1c81be88e6ca
-- title:
--   HKOT23 — Metrics
-- statement:
--   Operational definitions for the HKOT23 Metrics interface. The accompanying independent read-back expands every declaration. These definitions assert no tomography existence theorem.
-- source:
--   Haah, Kothari, O’Donnell, Tang, arXiv:2302.14066v2, Definitions 1.3–1.7, Sections 2–3, Appendices B–C; explicit finite-register implementation conventions are recorded in the code.

import Mathlib
import Definitions.hex_fb.hex_b4.Def_QAlgorithms_Defs_Basic

set_option autoImplicit false
noncomputable section
open QAlgorithms Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

namespace HKOT23

abbrev Unitary (d : ℕ) := Matrix.unitaryGroup (Fin d) ℂ

def traceNorm {I : Type*} [Fintype I] [DecidableEq I] (A : Matrix I I ℂ) : ℝ :=
  (cfc Real.sqrt (Aᴴ*A)).trace.re

def referenceOutput {d : ℕ} (U : Unitary d)
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  let B := Matrix.kronecker (U : Matrix (Fin d) (Fin d) ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)
  B*ρ*Bᴴ

def phaseOperatorDistance {d : ℕ} (U V : Unitary d) : ℝ :=
  sInf {r | ∃ z : ℂ, ‖z‖=1 ∧ r=specNorm
    (z • (U : Matrix (Fin d) (Fin d) ℂ)-(V : Matrix (Fin d) (Fin d) ℂ))}

/-- The path-length definition in HKOT23 Definition 1.5. Smoothness is required
on the closed parameter interval; endpoint values of `deriv` do not affect the
integral. All matrix norms in the length are operator norms. -/
def intrinsicDistance {d : ℕ} (U V : Unitary d) : ℝ :=
  sInf {r | ∃ γ : ℝ → Matrix (Fin d) (Fin d) ℂ,
    ContDiffOn ℝ ⊤ γ (Set.Icc 0 1) ∧ γ 0=U ∧ γ 1=V ∧
    (∀ t ∈ Set.Icc (0:ℝ) 1, γ t ∈ Matrix.unitaryGroup (Fin d) ℂ) ∧
    r=∫ t in (0:ℝ)..1, specNorm (deriv γ t)}

def phaseIntrinsicDistance {d : ℕ} (U V : Unitary d) : ℝ :=
  sInf {r | ∃ W : Unitary d, ∃ z : ℂ, ‖z‖=1 ∧
    (W : Matrix (Fin d) (Fin d) ℂ)=z • (V : Matrix (Fin d) (Fin d) ℂ) ∧
    r=intrinsicDistance U W}

/-- Full diamond norm of the channel difference, rather than half that norm.
For channels an input-sized reference suffices. -/
def fullDiamondDistance {d : ℕ} (U V : Unitary d) : ℝ :=
  sSup {r | ∃ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    ρ.PosSemidef ∧ ρ.trace=1 ∧ r=traceNorm (referenceOutput U ρ-referenceOutput V ρ)}

/-- HKOT23 Eq. (9), specialized to unitary channels. -/
def entanglementInfidelity {d : ℕ} (U V : Unitary d) : ℝ :=
  1-Complex.normSq (Matrix.trace
    ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ*(V : Matrix (Fin d) (Fin d) ℂ)))/(d:ℝ)^2

end HKOT23


