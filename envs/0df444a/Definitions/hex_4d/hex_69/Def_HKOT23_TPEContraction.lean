-- Prove2me | Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
-- name    : HKOT23_TPEContraction
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-11-27T18:06:02.903027+00:00
-- url     : https://prove2.me/theorems/4d69ab8f-318b-5012-ad2e-78dc57f70019
-- title:
--   Tensor moment operators and Born test tensors
-- statement:
--   Paired tensor coordinates display the first copy separately. The input vector is the sum of d distinct coordinate vectors corresponding to constant columns; the test vector contains the unknown state density coefficients and fixed remaining indices. The moment matrix is the paired-coordinate representation of the (k+1)-copy unitary moment. Ensemble moment operators and Born-weighted expectations use Bochner integration over the Borel unitary group, for both finite and Haar distributions. No design approximation or efficient construction is asserted by these definitions.
-- source:
--   Haah--Kothari--O'Donnell--Tang, arXiv:2302.14066v2, Appendix C, pp. 39-40, Eqs. (103), (110)-(111); BHH16 Definition 1 and Eqs. (4)-(6). https://arxiv.org/pdf/2302.14066v2

import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_dc.hex_3b.Def_QAlgorithms_Defs_SchurUnitaryEnsembles

set_option autoImplicit false
noncomputable section

namespace HKOT23

/-- Paired tensor indices with the first tensor factor displayed separately. -/
abbrev MomentIndex (d k : ℕ) :=
  (Fin d × Fin d) × ((Fin k → Fin d) × (Fin k → Fin d))

/-- Vectorization of the sum of the d mutually orthogonal constant-column
projectors in the input to the (k+1)-copy twirling channel. -/
def tpeColumnInput (d k : ℕ) : EuclideanSpace ℂ (MomentIndex d k) :=
  ∑ j : Fin d, EuclideanSpace.single ((j,j),((fun _ => j),(fun _ => j))) 1

/-- Test tensor for the Born-weighted monomial of HKOT23 Eq. (111). -/
def tpeBornTest {d k : ℕ} (u : EuclideanSpace ℂ (Fin d))
    (rows cols : Fin k → Fin d) : EuclideanSpace ℂ (MomentIndex d k) :=
  WithLp.toLp 2 fun z => if z.2=(rows,cols) then
    u.ofLp z.1.1 * star (u.ofLp z.1.2) else 0

/-- Matrix of U^(tensor(k+1)) tensor conjugate(U)^(tensor(k+1)), after
reordering paired tensor indices. Its operator norm is the norm in BHH16
Definition 1; identifying a distribution's average is a separate step. -/
def tpeMomentMatrix {d k : ℕ} (V : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (MomentIndex d k) (MomentIndex d k) ℂ := Matrix.of fun x y =>
  (V x.1.1 y.1.1 * star (V x.1.2 y.1.2)) *
    ∏ q, V (x.2.1 q) (y.2.1 q) * star (V (x.2.2 q) (y.2.2 q))

/-- The (k+1)-copy moment representation of one unitary. -/
def unitaryMomentMap (d k : ℕ) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    EuclideanSpace ℂ (MomentIndex d k) →L[ℂ] EuclideanSpace ℂ (MomentIndex d k) :=
  (Matrix.toEuclideanCLM (n := MomentIndex d k) (𝕜 := ℂ))
    (tpeMomentMatrix (k := k) (U : Matrix (Fin d) (Fin d) ℂ))

/-- Ensemble moment operator in BHH16 Definition 1, in paired coordinates. -/
def averagedMoment (d k : ℕ) (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ)) :
    EuclideanSpace ℂ (MomentIndex d k) →L[ℂ] EuclideanSpace ℂ (MomentIndex d k) :=
  ∫ U, unitaryMomentMap d k U ∂μ

/-- Expectation in HKOT23 Eq. (111), including the conditional Born weight. -/
def averagedBornMoment {d k : ℕ}
    (μ : MeasureTheory.Measure (Matrix.unitaryGroup (Fin d) ℂ))
    (u : EuclideanSpace ℂ (Fin d)) (rows cols : Fin k → Fin d) : ℂ :=
  ∫ U, ∑ j, (Complex.normSq
    ((U : Matrix (Fin d) (Fin d) ℂ).conjTranspose.mulVec u.ofLp j) : ℂ)*
      columnMonomial (U : Matrix (Fin d) (Fin d) ℂ) j rows cols ∂μ

end HKOT23


