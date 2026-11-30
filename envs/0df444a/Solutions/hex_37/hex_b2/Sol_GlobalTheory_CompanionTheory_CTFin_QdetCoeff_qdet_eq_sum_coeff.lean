-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CTFin.QdetCoeff.qdet_eq_sum_coeff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:22:38.094261+00:00
-- url     : https://prove2.me/submissions/9a28e3ca-cf52-4f91-9b47-3ef38b5bff9e

import Mathlib
import Definitions.hex_94.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CapS
import Definitions.hex_6a.hex_15.Def_GroundTheory_IdeleRoots_ConstantFrames_GaugeExistence_QdetSub
import Definitions.hex_4b.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuantumDeterminantPolynomialCoefficients
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_78.hex_96.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_evU_apply
import Theorems.hex_79.hex_1b.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_evU_qdetPoly
import Theorems.hex_fc.hex_ab.Thm_GroundTheory_BlockD_FourierDecayAlt_GaugeExists_natDegree_qdetPoly_le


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
theorem _root_.solution {A : Type} [Ring A] [Algebra ℂ A] (n : ℕ) (E : Fin n → Fin n → A) (w : ℂ) :
    Formalism.REAL.qdet E w = ∑ j ∈ Finset.range (n + 1), w ^ j • (qdetPoly E).coeff j := by
  rw [← evU_qdetPoly E w, evU_apply, eval₂_eq_sum_range' _ (Nat.lt_succ_of_le (natDegree_qdetPoly_le E))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [RingHom.id_apply, ← map_pow, Algebra.smul_def, Algebra.commutes]
end GlobalTheory.CompanionTheory.CTFin.QdetCoeff
