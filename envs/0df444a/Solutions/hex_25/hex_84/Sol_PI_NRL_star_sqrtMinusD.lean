-- Prove2me | solution 1 for PI.NRL.star_sqrtMinusD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-30T16:45:24.605373+00:00
-- url     : https://prove2.me/submissions/c668a929-9267-4ed5-a828-f3d8d2c63ad0

import Mathlib
import Definitions.hex_24.hex_2e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_NormRepStepOfTrace
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_ae.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_StarSqrtMinusD
import Theorems.hex_46.hex_b7.Thm_PI_NRL_star_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.FrobeniusOrbits Polynomial
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.NRL
theorem _root_.solution (D : D7) : star D.host.sqrtMinusD = -D.host.sqrtMinusD := by
  apply D.host.φ₀.injective
  have h : D.host.φ₀ D.host.sqrtMinusD = Complex.I * (Real.sqrt D.host.d : ℂ) := D.host.φ₀_mem
  rw [star_emb, map_neg, h, map_mul, Complex.conj_I, Complex.conj_ofReal]
  ring
end PI.NRL
