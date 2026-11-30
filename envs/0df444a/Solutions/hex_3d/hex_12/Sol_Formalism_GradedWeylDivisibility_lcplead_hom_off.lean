-- Prove2me | solution 1 for Formalism.GradedWeylDivisibility.lcplead_hom_off
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T23:12:12.897413+00:00
-- url     : https://prove2.me/submissions/e93940d7-5240-4e33-b3bf-e88ebb8ce426

import Definitions.hex_39.hex_1e.Def_Formalism_GradedWeylDivisibility_StatementC
import Definitions.hex_ae.hex_2c.Def_Formalism_GradedWeylDivisibility_FockSpaceTableaux_LCpleadLemmas
import Theorems.hex_8a.hex_51.Thm_Formalism_GradedWeylDivisibility_lcplead_weight_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
open scoped MonomialOrder
noncomputable section
open Formalism Formalism.GradedWeylDivisibility
variable {B : Type*} [CommRing B] {r n : ℕ} {l j : Fin n}
namespace Formalism.GradedWeylDivisibility
theorem _root_.solution (hlj : l ≠ j) {ω : Fin r × Fin n →₀ ℕ} {g : MvPolynomial (Fin r × Fin n) B}
    (hg : IsWeightedHomogeneous (pairW l j) g ω) {m : Fin r × Fin n →₀ ℕ} (hm : m ∈ g.support)
    (b : Fin r) (t : Fin n) (htl : t ≠ l) (htj : t ≠ j) : m (b, t) = ω (b, t) := by
  rw [← hg (mem_support_iff.mp hm), lcplead_weight_apply l j hlj m b t, if_neg htl, if_neg htj]
end Formalism.GradedWeylDivisibility
