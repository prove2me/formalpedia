-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.QdetCoeff.qdetPoly_coeff_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:01:42.621695+00:00
-- url     : https://prove2.me/submissions/1ea2e27c-f81e-4111-bf99-51fe13936527

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
import Theorems.hex_09.hex_58.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_coeff_qdetPoly_top
import Theorems.hex_bf.hex_34.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_prod_linear


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep MeasureTheory PositivityTheory.Affgl GlobalTheory.CompanionTheory.CTFin
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CTFin GlobalTheory.CompanionTheory.CTFin.QdetCoeff
open Polynomial GroundTheory.BlockD.FourierDecayAlt.GaugeExists
namespace GlobalTheory.CompanionTheory.CTFin.QdetCoeff
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] (n : ℕ) (E : Fin n → Fin n → A) :
    (qdetPoly E).coeff n = 1 := by
  rw [coeff_qdetPoly_top E n (by omega), (prod_linear n _).2.1]
end GlobalTheory.CompanionTheory.CTFin.QdetCoeff
