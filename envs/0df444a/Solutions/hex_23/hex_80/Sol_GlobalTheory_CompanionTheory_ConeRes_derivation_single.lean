-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeRes.derivation_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:27:18.167865+00:00
-- url     : https://prove2.me/submissions/b4b8c994-4e96-41dc-be0f-a87f38c5f251

import Mathlib
import Definitions.hex_6e.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LaurentPartialDerivationUnique
import Theorems.hex_6b.hex_7e.Thm_GlobalTheory_CompanionTheory_ConeRes_logDer_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeRes
open AddMonoidAlgebra
variable {K : Type} [Field K] {d : ℕ}
namespace GlobalTheory.CompanionTheory.ConeRes
theorem _root_.solution (k : Fin d)
    (D : Derivation K (AddMonoidAlgebra K (Fin d →₀ ℤ)) (AddMonoidAlgebra K (Fin d →₀ ℤ)))
    (hD : ∀ j : Fin d, D (single (Finsupp.single j 1) 1) = if j = k then 1 else 0)
    (m : Fin d →₀ ℤ) :
    D (single m 1) = (m k) • single (m - Finsupp.single k 1) (1 : K) := by
  have key : logDer D = (zmultiplesHom (AddMonoidAlgebra K (Fin d →₀ ℤ))
      (single (-Finsupp.single k 1) (1 : K))).comp (Finsupp.applyAddHom k) := by
    refine Finsupp.addHom_ext' fun j => AddMonoidHom.ext_int ?_
    simp only [AddMonoidHom.comp_apply, Finsupp.singleAddHom_apply, logDer_apply, hD,
      Finsupp.applyAddHom_apply, zmultiplesHom_apply]
    by_cases hj : j = k
    · subst hj
      simp
    · simp [hj]
  have hm : (single m (1 : K)) * single (-m) 1 = 1 := by
    rw [single_mul_single, one_mul, add_neg_cancel, one_def]
  have h1 : logDer D m = (m k) • single (-Finsupp.single k 1) (1 : K) := by
    rw [key]
    simp
  calc D (single m 1) = single m 1 * logDer D m := by
        rw [logDer_apply, ← mul_assoc, hm, one_mul]
    _ = _ := by
        rw [h1, mul_smul_comm, single_mul_single, one_mul, sub_eq_add_neg]
end GlobalTheory.CompanionTheory.ConeRes
