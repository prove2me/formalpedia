-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CapelliTwoByTwo.normSq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:13:57.460461+00:00
-- url     : https://prove2.me/submissions/e41b308a-3a1a-4c4a-96da-3e536b815c88

import Definitions.hex_41.hex_47.Def_Formalism_HermitianCurvature_FrameMinor
import Definitions.hex_ba.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorRepresentations
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_fa.hex_ce.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliCoordinates
import Definitions.hex_ff.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AnisotropicColumnSums
import Definitions.hex_b3.hex_f3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameEntries
import Definitions.hex_39.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliTwoByTwo
import Theorems.hex_c9.hex_59.Thm_Formalism_FourierDecayAlt_P_CapelliTwoByTwo_herm_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped ContDiff
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CapelliTwoByTwo
namespace Formalism.FourierDecayAlt.P.CapelliTwoByTwo
theorem _root_.solution {r : ℕ} {v w : Fin (2 * r + 0 + 1) → ℂ} (hv : inWb 0 r v) (hw : inWb 0 r w) :
    Complex.normSq (herm (Hpk 0 r) v w) = Tz 0 r v * Tz 0 r w := by
  have e : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have e2 : ∀ z : ℂ, Complex.normSq (star z) = Complex.normSq z := fun z => Complex.normSq_conj z
  rw [herm_zero hv, Tz, Tz, herm_zero hv, herm_zero hw]
  simp only [Complex.normSq_neg, Complex.normSq_mul, Complex.neg_re, neg_neg, e, e2]
  ring
end Formalism.FourierDecayAlt.P.CapelliTwoByTwo
