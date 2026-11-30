-- Prove2me | solution 1 for GlobalTheory.MomN.MahlerProd.BJ_rename
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T13:14:23.907455+00:00
-- url     : https://prove2.me/submissions/2d08ee08-7d31-4d34-be76-84500fcbf036

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
import Theorems.hex_60.hex_28.Thm_GlobalTheory_MomN_MahlerProd_LJ_monomial
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_MomN_MahlerProd_BJ_monomial
import Theorems.hex_4e.hex_c6.Thm_GlobalTheory_MomN_MahlerProd_split_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
open MvPolynomial
variable {κ : Type} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.MomN.MahlerProd
theorem _root_.solution (v : κ → V) (F G : V → ℂ) (p q : MvPolynomial κ ℂ) :
    BJ v F G (rename Sum.inl p * rename Sum.inr q) = LJ v F p * LJ v G q := by
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    induction q using MvPolynomial.induction_on' with
    | monomial b d =>
      rw [rename_monomial, rename_monomial, monomial_mul, BJ_monomial, LJ_monomial, LJ_monomial, split_rename]
      ring
    | add q q' hq hq' => rw [map_add, mul_add, map_add, hq, hq', map_add, mul_add]
  | add p p' hp hp' => rw [map_add, add_mul, map_add, hp, hp', map_add, add_mul]
end GlobalTheory.MomN.MahlerProd
