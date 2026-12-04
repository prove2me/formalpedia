-- Prove2me | solution 1 for GlobalTheory.BranchFormula.prod_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T10:48:45.245151+00:00
-- url     : https://prove2.me/submissions/e04a1f05-ab3a-4af8-904f-4fc56acb79c4

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SplitLastBlockActX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.BranchFormula
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Col.Br
namespace GlobalTheory.BranchFormula
theorem _root_.solution {M : Type*} [CommMonoid M] {N n : ℕ} (hN : N = n + 1) (f : Fin N → M) :
    ∏ a, f a = (∏ a : Fin n, f (iC hN a)) * f (iL hN) := by
  subst hN
  exact Fin.prod_univ_castSucc f
end GlobalTheory.BranchFormula
