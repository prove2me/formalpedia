-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.QuantumMinorCommutation.detVec_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:02:36.303343+00:00
-- url     : https://prove2.me/submissions/35c92de2-a748-433e-8864-c5c32fc1995f

import Definitions.hex_32.hex_1b.Def_Formalism_HermitianCurvature_StatementQr
import Definitions.hex_20.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LemmaDDeterminantIdentity
import Definitions.hex_26.hex_27.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_QuantumDetHighestWeightHolds
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_bf.hex_5f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorCommutatorQuantumDet
import Definitions.hex_85.hex_d7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuantumMinorCommutation
import Theorems.hex_fc.hex_13.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_minorVec_gen
import Theorems.hex_cb.hex_49.Thm_Formalism_FourierDecayAlt_P_QuantumMinorCommutation_skip_one_eq_succAbove
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_2a.hex_78.Thm_PI_QnCovHatW_skip_one_eq_succAbove
import Theorems.hex_26.hex_3c.Thm_PI_QnZeroLevelWork_skip_one_eq_succAbove


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.QuantumMinorCommutation
open Formalism.REAL Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Qr
namespace Formalism.FourierDecayAlt.P.QuantumMinorCommutation
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] {m : ℕ} (E : Fin (m + 1) → Fin (m + 1) → A)
    (y : Fin (m + 1) → A) (hE : GlRel E) (hy : IsVec E y) (w : ℂ) (j : Fin (m + 1)) :
    qdet E w * y j = y j * qdet E w -
      ∑ l : Fin (m + 1), (((-1 : ℤ) ^ ((j : ℕ) + (l : ℕ)) : ℤ) : A) *
        (y l * qminor (t := m) E (skip1 j) (skip1 l) w) := by
  have h := minorVec_gen E hE y hy id id j (fun k => Fin.succAbove_ne j k) w
  simp only [id, Function.id_comp] at h
  simp only [skip_one_eq_succAbove]
  exact h
end Formalism.FourierDecayAlt.P.QuantumMinorCommutation
