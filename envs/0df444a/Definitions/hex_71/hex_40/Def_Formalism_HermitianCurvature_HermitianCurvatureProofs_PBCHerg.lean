-- Prove2me | Definitions.hex_71.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCHerg
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCHerg
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T20:51:25.022494+00:00
-- url     : https://prove2.me/theorems/7140c954-29e3-5579-8ffa-c22eafe0e036
-- title:
--   PBCHerg
-- statement:
--   Definitions and structural lemmas for PBCHerg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCHerg.lean

import Definitions.hex_39.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
def psiG (g : ℝ) (l c : ℂ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((2 * (l * c).re / g : ℝ) : ℂ))
def Fz (Y : Finset H) (κ : H → H → ℂ) (D : Fin f → H → H → ℂ → ℂ) (z : crystallineComparison.V f) : ℂ :=
  ∑ h ∈ Y, ∑ h' ∈ Y, κ h h' * ∏ v, D v h h' (z v)
def Nz (Y : Finset H) (κ : H → H → ℂ) (D : Fin f → H → H → ℂ → ℂ) (z : crystallineComparison.V f) : ℝ :=
  if Good z then (Fz Y κ D z).re else 0
end
end Formalism.FourierDecayAlt.P.PBC


