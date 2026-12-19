-- Prove2me | solution 1 for CVQKD.Discrete.bargmann_basis
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:57.122905+00:00
-- url     : https://prove2.me/submissions/62b8f58e-5fcb-4769-82ae-48fdb9dcbf0d

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent

noncomputable section

/-! Full one-mode vectors with Bargmann functions exp(tz) z^k / √(k!).
The power series is handled in the existing occupation Hilbert space. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace
open CVQKD.Components CVQKD.Heterodyne CVQKD.Fock MeasureTheory InnerProductSpace
open CVQKD
open CVQKD.Discrete

theorem solution (z : ℂ) (k : ℕ) :
    bargmann z (oneModeBasis k) = z ^ k / (rootFac k : ℂ) := by
  rw [bargmann_apply, oneModeBasis_eq_ket, oneModeCoherent, opticalCoherent_inner_occupationKet]
  simp only [opticalCoeff, exponentialCoeff, occupationWeight, occupationFactorial_prod,
    Fin.prod_univ_one, oneCopyAlice_norm_sq, oneModeAmplitude_apply, oneOccupation_apply,
    map_mul, map_div₀, map_pow, Complex.conj_ofReal, starRingEnd_self_apply, RCLike.norm_conj]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_div, add_neg_cancel,
    Real.exp_zero, Complex.ofReal_one, one_mul]
  rfl
