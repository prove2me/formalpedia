-- Prove2me | Definitions.hex_34.hex_2d.Def_HKOT23_OutputChannel
-- name    : HKOT23_OutputChannel
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-27T11:38:14.422444+00:00
-- url     : https://prove2.me/theorems/342d0e04-0dcb-50db-86f5-c79d0dff5ef2
-- title:
--   HKOT23 — OutputChannel
-- statement:
--   Operational definitions for the HKOT23 OutputChannel interface. The accompanying independent read-back expands every declaration. These definitions assert no tomography existence theorem.
-- source:
--   Haah, Kothari, O’Donnell, Tang, arXiv:2302.14066v2, Definitions 1.3–1.7, Sections 2–3, Appendices B–C; explicit finite-register implementation conventions are recorded in the code.

import Definitions.hex_2d.hex_5b.Def_HKOT23_Experiments

set_option autoImplicit false
noncomputable section
namespace HKOT23.Experiment

/-- The actual averaged channel obtained by applying the estimated unitary,
including the external reference system. The expectation uses the experiment's
Born law, not a separately supplied distribution. -/
def referenceAverage {d a : ℕ} (P : Experiment d a (Unitary d))
    (U : Unitary d) (ψ : EuclideanSpace ℂ (Register d a))
    (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  Matrix.of fun i j => (P.expectation U ψ (fun V => (referenceOutput V ρ i j).re) : ℂ)+
    Complex.I*(P.expectation U ψ (fun V => (referenceOutput V ρ i j).im) : ℂ)

def mixedChannelDiamond {d a : ℕ} (P : Experiment d a (Unitary d))
    (U : Unitary d) (ψ : EuclideanSpace ℂ (Register d a)) : ℝ :=
  open scoped ComplexOrder in
  sSup {r | ∃ ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ,
    ρ.PosSemidef ∧ ρ.trace=1 ∧ r=traceNorm (P.referenceAverage U ψ ρ-referenceOutput U ρ)}

end HKOT23.Experiment


