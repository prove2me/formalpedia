-- Prove2me | solution 1 for GlobalTheory.FlagPoly.DiscLin.rename_swapAt_delPol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T11:09:02.678799+00:00
-- url     : https://prove2.me/submissions/2cbf6dc4-6c01-424c-8518-2f3695472cba

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_d9.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntisymmetricDiscriminantInvariant
import Theorems.hex_86.hex_ae.Thm_GlobalTheory_FlagPoly_DiscLin_rootProd_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
open GlobalTheory GlobalTheory.FlagPoly GlobalTheory.FlagPoly.DiscLin
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
namespace GlobalTheory.FlagPoly.DiscLin
theorem _root_.solution (τ : ι) (a b : Fin N) (hab : a ≠ b) :
    rename (swapAt τ a b) (delPol ι N) = -delPol ι N := by
  unfold delPol
  rw [map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ τ),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ τ), ← neg_mul]
  congr 1
  · rw [← rootProd_swap (fun c => (X (τ, c) : Pol ι N)) a b hab]
    simp only [map_prod]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun d _ => ?_
    split_ifs <;> simp [swapAt]
  · refine Finset.prod_congr rfl fun t ht => ?_
    have ht' : t ≠ τ := Finset.ne_of_mem_erase ht
    simp only [map_prod]
    refine Finset.prod_congr rfl fun c _ => Finset.prod_congr rfl fun d _ => ?_
    split_ifs <;> simp [swapAt, ht']
end GlobalTheory.FlagPoly.DiscLin
