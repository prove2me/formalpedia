-- Prove2me | solution 1 for GlobalTheory.T.lattice_padic_grading_compare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:02.555391+00:00
-- url     : https://prove2.me/submissions/da5e1814-bacb-42fe-9fcf-bb926d1bde12

import Mathlib
import Definitions.hex_f6.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingCompare
import Mathlib
import Definitions.hex_67.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPart
import Definitions.hex_11.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticePadicGradingCompareStatement
import Theorems.hex_9c.hex_cd.Thm_GlobalTheory_LocIndex_padicValNat_relIndex_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.LieHt GlobalTheory.LieRead
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (g p : ℕ) [Fact p.Prime] (L L' : Submodule (𝓞 K) (Fin g → K)) (x x' : Fin g → Fin g → K) (s s' : ℕ), Full L → Full L' → L ≤ L' → (∀ i, x i ∈ L) → LinearIndependent K x → ¬ p ∣ s → (∀ v ∈ L, (s : K) • v ∈ Submodule.span (𝓞 K) (Set.range x)) → (∀ i, x' i ∈ L') → LinearIndependent K x' → ¬ p ∣ s' → (∀ v ∈ L', (s' : K) • v ∈ Submodule.span (𝓞 K) (Set.range x')) → (padicValNat p (L.toAddSubgroup.relIndex L'.toAddSubgroup) : ℤ) = padicValRat p (Algebra.norm ℚ (Matrix.of fun i k => x k i).det) - padicValRat p (Algebra.norm ℚ (Matrix.of fun i k => x' k i).det) := by
  first | exact @GlobalTheory.LocIndex.padicValNat_relIndex_eq | exact GlobalTheory.LocIndex.padicValNat_relIndex_eq | (intros; apply GlobalTheory.LocIndex.padicValNat_relIndex_eq <;> assumption)
end _root_.GlobalTheory.T
