-- Prove2me | solution 1 for GlobalTheory.CapelliTop.sum_smul_Tm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:05:46.448193+00:00
-- url     : https://prove2.me/submissions/0f26fca5-e9f4-4e41-9c48-5985052478ff

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_1e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BasicLift
import Definitions.hex_7e.hex_10.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ShiftedGeneratorEqIteSmulAdd
import Definitions.hex_22.hex_66.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliDetConjugateTopCoefficient
import Theorems.hex_29.hex_f8.Thm_Formalism_REAL_shiftedGenerator_eq_ite_smul_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.REAL Formalism.QuantumDeterminants MeasureTheory GlobalTheory.HatNF
open GlobalTheory GlobalTheory.CapelliTop
variable {A : Type} [Ring A] [Algebra ℂ A]
namespace GlobalTheory.CapelliTop
theorem _root_.solution {n : ℕ} (E : Fin n → Fin n → A) (q : Fin n → ℂ) (u : ℂ) (a : Fin n) :
    ∑ d, q d • Tm E u a d = (q a * u) • (1 : A) + ∑ d, q d • E a d := by
  simp [shiftedGenerator_eq_ite_smul_add, Finset.sum_add_distrib, smul_smul, ite_smul]
end GlobalTheory.CapelliTop
