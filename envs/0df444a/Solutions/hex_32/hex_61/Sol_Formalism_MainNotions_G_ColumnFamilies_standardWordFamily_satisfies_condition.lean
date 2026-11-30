-- Prove2me | solution 1 for Formalism.MainNotions.G.ColumnFamilies.standardWordFamily_satisfies_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T20:05:24.753176+00:00
-- url     : https://prove2.me/submissions/869cbcc3-a18f-46cb-863f-6b465b54c8da

import Definitions.hex_61.hex_c1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_RestSplit
import Definitions.hex_18.hex_dd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialPolynomialIdentities_CardPathIndexWeightMemEqMulChoose
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4f.hex_01.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A3ev_map_psi
import Theorems.hex_6e.hex_25.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_genMat_det_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Finset MvPolynomial
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ColumnFamilies
open Formalism.InvariantFactorPaths.GelfandTsetlinBases
variable {n : ℕ}
namespace Formalism.MainNotions.G.ColumnFamilies
theorem _root_.solution (hW : RestWord) (k : Type) [Field k] {i N : ℕ} (hi : i ≤ N) (isVec : ℕ → Bool) (B : ℕ → ℕ)
    (pi : Set (Fin n → ℤ)) (hpi : LowerC pi) (x : PathIdx n N isVec B) (hx : x.1.1 i ∈ pi) :
    GoodC k isVec i pi (psiFam k n N isVec B x) := by
  intro e he ha
  rw [psiFam, A3ev.map_psi (algebraMap k (GenField k n)) x.2.1 x.2.2.2.1] at he
  exact hpi _ hx _ ha (hW (GenField k n) n N i isVec B x.1.1 x.1.2 _ _
    (Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A3ev.genMat_det_ne k n))) x.2.1 x.2.2.2.1 hi e he)
end Formalism.MainNotions.G.ColumnFamilies
