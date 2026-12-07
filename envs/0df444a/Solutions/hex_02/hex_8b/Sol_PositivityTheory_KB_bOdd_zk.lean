-- Prove2me | solution 1 for PositivityTheory.KB.bOdd_zk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:10.06279+00:00
-- url     : https://prove2.me/submissions/0d59d48c-45c7-452c-bf4c-a739d493db5b

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_df.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_FinalOdd
import Mathlib
import Definitions.hex_56.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_TorsionIntegers_Bridge
import Theorems.hex_65.hex_02.Thm_PositivityTheory_KB_lev_zk
import Theorems.hex_3c.hex_65.Thm_PositivityTheory_KB_zSeq_zk
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_61.hex_45.Thm_PositivityTheory_KB_SplitAffineSpectral_span
import Theorems.hex_2e.hex_04.Thm_PositivityTheory_KB_bStarOdd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open UpperTheory.V.KL
namespace PositivityTheory.KB
private theorem rank_heq (R : Type) [CommRing R] (m : ℕ) {X : Type} {a b : ℕ} (e : a = b)
    (f : X → grpH (GL (Fin a) R) m) (g : X → grpH (GL (Fin b) R) m) (h : ∀ x, HEq (f x) (g x)) :
    Module.rank ℤ (Submodule.span ℤ (Set.range f)) = Module.rank ℤ (Submodule.span ℤ (Set.range g)) := by
  subst e
  obtain rfl : f = g := funext fun x => eq_of_heq (h x)
  rfl
end PositivityTheory.KB
end

set_option autoImplicit false
open UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB
namespace PositivityTheory.KB
theorem _root_.solution : UpperTheory.V.ZK.BOdd := fun L _ _ hL k hk hr l hl n hn =>
  (rank_heq _ _ (lev_zk l n k) _ _ fun x => zSeq_zk _ hl x k).le.trans (bStarOdd L hL k hk hr l hl n hn)
end PositivityTheory.KB
