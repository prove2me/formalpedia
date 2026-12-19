-- Prove2me | solution 1 for CVQKD.Invariant.polynomialVector_fixed_iff
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:46.414621+00:00
-- url     : https://prove2.me/submissions/1f2e500b-289e-45ec-8747-509546ac7dcf

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_1b.hex_ee.Def_CVQKD_Invariant_PassiveAction
import Definitions.hex_88.hex_ca.Def_CVQKD_Invariant_SecondQuantization
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial

theorem solution (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ) :
    polynomialVector p ∈ fixedSpace n ↔
      ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p := by
  rw [mem_fixedSpace]
  simp only [passiveAction_polynomial, polynomialVector_injective.eq_iff]
