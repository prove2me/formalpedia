-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.PurPf.purT_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:42:39.960277+00:00
-- url     : https://prove2.me/submissions/6047ebef-c614-46a6-b460-c568fdf1fef1

import Definitions.hex_d7.hex_86.Def_Development_EtaleCohomology_CohomologicalPurity_LeafGysinPf
import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Theorems.hex_25.hex_54.Thm_LateralTheory_CohomologicalPurity_PurPf_bij_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.CohomologicalPurity
open LateralTheory.CohomologicalPurity.PurPf
namespace LateralTheory.CohomologicalPurity.PurPf
theorem _root_.solution {d : ℕ} (T : ∀ P : SP d, Tube P) (q : ℕ) [NeZero q] (P : SP d) (hq : IsUnit (q : Γ(P.X, ⊤)))
    (n i : ℤ) : Function.Bijective (purT T q P n i) := by
  classical
  have h : q ≠ 0 ∧ IsUnit (q : Γ(P.X, ⊤)) := ⟨NeZero.ne q, hq⟩
  unfold purT
  rw [dif_pos h]
  refine bij_comp (bij_comp (AddEquiv.bijective _) ?_) (bij_comp (AddEquiv.bijective _) (((T P).ok q hq).2.1 i n))
  exact ((T P).ok q hq).2.2.2 n i
end LateralTheory.CohomologicalPurity.PurPf
