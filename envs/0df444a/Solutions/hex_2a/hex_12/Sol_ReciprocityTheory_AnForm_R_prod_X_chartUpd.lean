-- Prove2me | solution 1 for ReciprocityTheory.AnForm.R.prod_X_chartUpd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T07:58:37.659289+00:00
-- url     : https://prove2.me/submissions/06d8ad36-0508-4fae-925b-23e752f11caf

import Definitions.hex_a2.hex_b7.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypA
import Definitions.hex_61.hex_ba.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjHypC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.R
open MvPolynomial AlgebraicGeometry CategoryTheory
noncomputable section
variable {K : Type} [Fintype K] [Nonempty K] {ι : K → Type} [∀ k, Fintype (ι k)]
open Classical
namespace ReciprocityTheory.AnForm.R
theorem _root_.solution (p : (k : K) → ι k) (q : Σ k, ι k) :
    (∏ k, (X ⟨k, chartUpd p q k⟩ : MvPolynomial (Σ k, ι k) ℂ)) =
      (∏ k ∈ Finset.univ.erase q.1, (X ⟨k, p k⟩ : MvPolynomial (Σ k, ι k) ℂ)) * X q := by
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q.1)]
  congr 1
  · refine Finset.prod_congr rfl fun k hk => ?_
    rw [chartUpd, Function.update_of_ne (Finset.ne_of_mem_erase hk)]
  · rw [chartUpd, Function.update_self]
end ReciprocityTheory.AnForm.R
