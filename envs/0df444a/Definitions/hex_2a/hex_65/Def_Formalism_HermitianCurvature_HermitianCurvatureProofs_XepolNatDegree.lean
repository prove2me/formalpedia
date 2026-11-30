-- Prove2me | Definitions.hex_2a.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_XepolNatDegree
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T10:04:43.261577+00:00
-- url     : https://prove2.me/theorems/2a65c6da-0d85-594f-9ddc-e4620446fbec
-- title:
--   Xepol Nat Degree
-- statement:
--   Definitions and structural lemmas for Xepol Nat Degree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/XepolNatDegree.lean

import Definitions.hex_dc.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadDZKapLeft
import Mathlib.LinearAlgebra.Lagrange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Polynomial
namespace Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab
noncomputable section
section poly
def xpol (P : M.Par) (ρ : M.Ty P) : ℂ[X] := ∏ i ∈ Finset.Icc 1 (P.k - 1), (X + C ((M.rho P ρ i : ℝ) : ℂ))
def xepol (P : M.Par) (l : ℕ) (ρ : M.Ty P) : ℂ[X] :=
  ∏ i ∈ Finset.Icc 1 (P.k - 1) \ {l}, (X + C ((M.rho P ρ i : ℝ) : ℂ))
end poly
section ring
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
def fl (P : M.Par) (l : ℕ) (ρ : M.Ty P) : M.Ty P → ℂ := fun ρ0 => if M.Up P l ρ0 ρ then 1 else 0
end ring
end
end Formalism.FourierDecayAlt.P.CutMP.Gauge.GC.LNab


