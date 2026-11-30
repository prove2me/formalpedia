-- Prove2me | Definitions.hex_35.hex_fb.Def_HKOT23_Eigenphases
-- name    : HKOT23_Eigenphases
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-27T11:27:32.402461+00:00
-- url     : https://prove2.me/theorems/35fbf3a7-e331-4242-a62c-1b92a0ae66f2
-- title:
--   HKOT23 — Eigenphases
-- statement:
--   Operational definitions for the HKOT23 Eigenphases interface. The accompanying independent read-back expands every declaration. These definitions assert no tomography existence theorem.
-- source:
--   Haah, Kothari, O’Donnell, Tang, arXiv:2302.14066v2, Definitions 1.3–1.7, Sections 2–3, Appendices B–C; explicit finite-register implementation conventions are recorded in the code.

import Definitions.hex_a3.hex_b0.Def_HKOT23_Metrics

set_option autoImplicit false
noncomputable section
namespace HKOT23

abbrev PhaseSet := {S : Finset Real.Angle // S.Nonempty}

def eigenphases {d : ℕ} (U : Unitary d) : Finset Real.Angle :=
  open Classical in
  ((U : Matrix (Fin d) (Fin d) ℂ).charpoly.roots.toFinset).image
    (fun z => (Complex.arg z : Real.Angle))

/-- Hausdorff distance in the circle, minimized over a common phase shift.
Nonempty output sets are enforced by `PhaseSet`; the theorem assumes d>0. -/
def phaseHausdorff (S T : Finset Real.Angle) : ℝ :=
  sInf {r | ∃ θ : Real.Angle,
    r=Metric.hausdorffDist ((fun α => α+θ) '' (S : Set Real.Angle)) (T : Set Real.Angle)}

end HKOT23


