-- Prove2me | solution 1 for GlobalTheory.OddThetaNorm.oddTheta_add_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:10:46.245973+00:00
-- url     : https://prove2.me/submissions/fb595662-a656-4f2a-b8e6-1847763402f0

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_47.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AreaBoundedOfDiscrEqOne
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_9f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DifferentiableAtDerivAtZero
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Theorems.hex_30.hex_4c.Thm_P2M_GlobalTheory_OddThetaNorm_jacobiTheta__add_lattice_512bf7309fab
import Theorems.hex_53.hex_88.Thm_GlobalTheory_JacobiDeriv_thetaChar_half_half


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators UpperHalfPlane Real Pointwise
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.OddThetaNorm
namespace GlobalTheory.OddThetaNorm
theorem _root_.solution (u τ : ℂ) (m k : ℤ) :
    oddTheta τ (u + (m * τ + k)) =
      Complex.exp (π * Complex.I * (k - m - m ^ 2 * τ - 2 * m * u)) * oddTheta τ u := by
  rw [oddTheta, oddTheta, JacobiDeriv.thetaChar_half_half, JacobiDeriv.thetaChar_half_half,
    add_right_comm u, jacobiTheta₂_add_lattice, ← mul_assoc, ← mul_assoc, ← Complex.exp_add,
    ← Complex.exp_add]
  congr 2
  ring
end GlobalTheory.OddThetaNorm
