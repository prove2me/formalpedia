-- Prove2me | solution 1 for GlobalTheory.T.ultrametric_det_norm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:17.142554+00:00
-- url     : https://prove2.me/submissions/397c76a8-0830-4424-810b-5df7388eac3d

import Mathlib
import Definitions.hex_c3.hex_94.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormLe
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_24.hex_95.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormLeStatement
import Theorems.hex_ac.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_Fl_norm_det_le_pow_card_of_ultrametric


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A : Type) [NormedField A] [IsUltrametricDist A] (I : Type) [Fintype I] [DecidableEq I] (M : Matrix I I A) (r : ℝ), 0 ≤ r → (∀ a b, ‖M a b‖ ≤ r) → ‖M.det‖ ≤ r ^ Fintype.card I := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fl.norm_det_le_pow_card_of_ultrametric | exact GlobalTheory.CompanionTheory.Ar.Fl.norm_det_le_pow_card_of_ultrametric | (intros; apply GlobalTheory.CompanionTheory.Ar.Fl.norm_det_le_pow_card_of_ultrametric <;> assumption)
end _root_.GlobalTheory.T
