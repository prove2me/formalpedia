-- Prove2me | solution 1 for OAI.BalancedTransport.Effectivity.rhoCoeffs_spec
-- status  : ACCEPTED   (prove)
-- author  : @fizzyinc3
-- created : 2026-10-19T05:23:34.369692+00:00
-- url     : https://prove2.me/submissions/48b5daaa-1db0-4603-80da-3f603214ff0a

import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity
import Definitions.hex_7d.hex_ed.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RhoAlgorithms

open OAI OAI.BalancedTransport OAI.BalancedTransport.Effectivity
open Polynomial
open scoped NNReal
theorem h44_rc (n : ℕ) : ∀ j, (rhoCoeffs n).getD j 0 = (rhoPolynomial n).coeff j := by
  induction n with
  | zero =>
    intro j
    rcases j with _ | j
    · simp [rhoCoeffs, rhoPolynomial]
    · simp [rhoCoeffs, rhoPolynomial, Polynomial.coeff_one]
  | succ n ih =>
    intro j
    simp only [rhoCoeffs, rhoPolynomial, rhoCoeffStep]
    rw [Polynomial.coeff_X_pow_mul']
    rcases j with _ | _ | m
    · simp
    · simp
    · rw [if_pos (by omega), show m + 1 + 1 - 2 = m by omega, Polynomial.coeff_sub,
        Polynomial.coeff_derivative, ← ih, ← ih]
      simp only [List.getD_cons_succ]
      by_cases hm : m < (rhoCoeffs n).length
      · rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hm]
        simp only [Option.map_some, Option.getD_some]
        push_cast; ring
      · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega),
          List.getD_eq_default _ _ (by omega)]
        simp

theorem solution (n j : ℕ) : (rhoCoeffs n).getD j 0 = (rhoPolynomial n).coeff j := by
  exact h44_rc n j

