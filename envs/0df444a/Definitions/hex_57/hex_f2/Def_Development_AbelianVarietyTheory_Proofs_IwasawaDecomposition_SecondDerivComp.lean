-- Prove2me | Definitions.hex_57.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondDerivComp
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SecondDerivComp
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-08T00:13:11.381671+00:00
-- url     : https://prove2.me/theorems/57f24374-6758-5f32-8471-e0b955ec5007
-- title:
--   Second Deriv Comp
-- statement:
--   Definitions and structural lemmas for Second Deriv Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SecondDerivComp.lean

import Mathlib
import Definitions.hex_38.hex_73.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FirstIndexEqOfUnfolded
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField MeasureTheory Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.HodgeDomain GlobalTheory.TrueCx
open scoped ComplexOrder ENNReal ContDiff Topology
namespace GlobalTheory.BetaInv
section General
variable {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
def antiFn (F : W → ℂ) (u : W) (w : W) : ℂ := (fderiv ℝ F w u + Complex.I * fderiv ℝ F w (Complex.I • u)) / 2
def levi (F : W → ℂ) (x u : W) : ℂ :=
  (fderiv ℝ (antiFn F u) x u - Complex.I * fderiv ℝ (antiFn F u) x (Complex.I • u)) / 2
end General
variable {ι : Type} [Fintype ι] {p q : ℕ}
end GlobalTheory.BetaInv


