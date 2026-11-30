-- Prove2me | solution 1 for GlobalTheory.SeriesSupportTest.galois_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:18:43.426281+00:00
-- url     : https://prove2.me/submissions/2e46a193-ff29-4d77-a3a2-92f684723725

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotFiniteIntegralClosure
import Definitions.hex_b9.hex_97.Def_Development_AbelianVarietyTheory_Counterexamples_DegenerateExamples_NotAdmissibleWithAmbientTop

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SeriesSupportTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders Polynomial
namespace GlobalTheory.SeriesSupportTest
theorem _root_.solution (D : D7) (P : Relabel D) (h : adm3 D)
    (hc : ∀ τ k f, IsLabel D k f → P.π k (labAct D τ k f) = labAct D τ k (P.π k f))
    (τ : ℂ ≃+* ℂ) (k : Fin 2) (f) (hf : IsLabel (rel D P) k f) :
    ((rel D P).ntypes.eSer k f).coeff.mapRange τ (map_zero τ) =
      ((rel D P).ntypes.eSer k (labAct (rel D P) τ k f)).coeff := by
  have hf' : IsLabel D k f := hf
  show (D.ntypes.eSer k (P.π k f)).coeff.mapRange τ (map_zero τ) =
    (D.ntypes.eSer k (P.π k (labAct D τ k f))).coeff
  rw [hc τ k f hf']
  exact h.1 τ k _ ((P.lab k f).2 hf')
end GlobalTheory.SeriesSupportTest
