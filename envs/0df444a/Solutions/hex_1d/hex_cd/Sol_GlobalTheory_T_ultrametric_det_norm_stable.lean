-- Prove2me | solution 1 for GlobalTheory.T.ultrametric_det_norm_stable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:21:19.882227+00:00
-- url     : https://prove2.me/submissions/da58face-469b-4999-aa80-9a4eaba7e004

import Mathlib
import Definitions.hex_22.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormStable
import Definitions.hex_92.hex_85.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_FactPrimes
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_cf.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_UltrametricDetNormStableStatement
import Theorems.hex_93.hex_06.Thm_GlobalTheory_CompanionTheory_Ar_Fl_norm_det_eq_of_entries_close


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
theorem _root_.solution : ∀ (A : Type) [NormedField A] [IsUltrametricDist A] (I : Type) [Fintype I] [DecidableEq I] (M M' : Matrix I I A) (r : ℝ), 0 < r → (∀ a b, ‖M a b‖ ≤ r) → (∀ a b, ‖M' a b - M a b‖ < r) → ‖M.det‖ = r ^ Fintype.card I → ‖M'.det‖ = r ^ Fintype.card I := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Fl.norm_det_eq_of_entries_close | exact GlobalTheory.CompanionTheory.Ar.Fl.norm_det_eq_of_entries_close | (intros; apply GlobalTheory.CompanionTheory.Ar.Fl.norm_det_eq_of_entries_close <;> assumption)
end _root_.GlobalTheory.T
