-- Prove2me | Definitions.hex_83.hex_a7.Def_HKOT23Verified_Def_HKOT23_MeasuredEnsembles
-- name    : HKOT23Verified_Def_HKOT23_MeasuredEnsembles
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-29T23:10:13.360746+00:00
-- url     : https://prove2.me/theorems/83a7c575-7e17-43ce-bc62-7f2a05c316bd
-- title:
--   Born-weighted single-copy and independent-batch laws
-- statement:
--   For a measure μ on U(d) and state vector u, the single-copy law on pairs (U,j) has density |(U†u)_j|² relative to μ times counting measure on the column labels. The batch law is the finite product of these single-copy laws. Probability normalization requires μ to be a probability measure and u to have unit norm. These are the actual measurement laws of HKOT23 Appendix C, rather than unweighted random-column distributions.
-- source:
--   Supporting lemma developed for HKOT23 Appendix C (arXiv:2302.14066v2, pp. 39–40) and the BHH16 moment-operator construction (arXiv:1208.0692v4, Definition 1 and Eq. (3)). This auxiliary statement is derived in the formalization; it is not asserted to be a numbered theorem of either paper.

import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Mathlib
section
set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace HKOT23

def singleBornWeight {d : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (z : Matrix.unitaryGroup (Fin d) ℂ × Fin d) : ℝ :=
  Complex.normSq ((z.1 : Matrix (Fin d) (Fin d) ℂ).conjTranspose.mulVec u.ofLp z.2)

/-- Actual joint law of a classically sampled basis and its single-copy
projective measurement outcome. There is no free measurement-outcome oracle. -/
def measuredPairLaw {d : ℕ} (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    (u : EuclideanSpace ℂ (Fin d)) : Measure (Matrix.unitaryGroup (Fin d) ℂ × Fin d) :=
  (μ.prod Measure.count).withDensity (fun z => ENNReal.ofReal (singleBornWeight u z))

/-- Independent copies of the measured pair, as used for Eq. (105). -/
def measuredBatchLaw {d : ℕ} (m : ℕ) (μ : Measure (Matrix.unitaryGroup (Fin d) ℂ))
    (u : EuclideanSpace ℂ (Fin d)) :=
  Measure.pi (fun _ : Fin m => measuredPairLaw μ u)

end HKOT23

end


