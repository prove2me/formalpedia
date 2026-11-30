-- Prove2me | Definitions.hex_cc.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpSumCoeffEqZeroOfVanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:47:56.67031+00:00
-- url     : https://prove2.me/theorems/ccd5def5-06d7-4287-afdb-5d5bf0054aba
-- title:
--   Exp Sum Coeff Eq Zero Of Vanishing
-- statement:
--   Definitions and structural lemmas for Exp Sum Coeff Eq Zero Of Vanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExpSumCoeffEqZeroOfVanishing.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
namespace GlobalTheory.ExpSumUniq
noncomputable def chr {N : ℕ} (μ : Fin N → ℝ) (t : Fin N → ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ j, (μ j : ℂ) * (t j : ℂ))
noncomputable def avg (R m : ℝ) : ℂ :=
  (R⁻¹ : ℂ) * ∫ s in (0:ℝ)..R, Complex.exp (2 * Real.pi * Complex.I * ((m : ℂ) * (s : ℂ)))
noncomputable def lim0 (m : ℝ) : ℂ := if m = 0 then 1 else 0
noncomputable def rho (R : ℝ) : Measure ℝ :=
  (ENNReal.ofReal R)⁻¹ • volume.restrict (Set.Ioc (0:ℝ) R)
end GlobalTheory.ExpSumUniq


