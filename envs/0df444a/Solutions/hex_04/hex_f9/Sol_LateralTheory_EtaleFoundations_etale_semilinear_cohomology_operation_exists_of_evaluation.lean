-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.etale_semilinear_cohomology_operation_exists_of_evaluation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:15:00.921154+00:00
-- url     : https://prove2.me/submissions/560f7565-ed18-4d43-bb12-35458534f475

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_bb.hex_78.Def_Development_EtaleCohomology_TateTwists_EtaleCochainSemilinearMapOnClasses
import Definitions.hex_84.hex_95.Def_Development_EtaleCohomology_TateTwists_EtaleSemilinearCohomologyOperationExistsOfEvalua
import Theorems.hex_56.hex_7e.Thm_GlobalTheory_EtC_pick_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory.EtaleFoundations.OpPf
namespace LateralTheory.EtaleFoundations
theorem _root_.solution (hB : LateralTheory.EtaleFoundations.pp_ev_basic) (hM : LateralTheory.EtaleFoundations.pp_ev_mk)
    (hD : LateralTheory.EtaleFoundations.pp_ev_delta) : LateralTheory.EtaleFoundations.EtaleCochainSemilinearMapOnClasses := by
  intro S R _ _ I J ρ
  refine ⟨fun E n α => img_cocycle hB hM hD ρ α, fun E n α β h => ?_⟩
  have hc : ∃ c : NatOp I J, ∀ (E : Spc) (n : ℤ) (α : Cocycle ((chains S).obj E) I n) (β : Cocycle ((chains R).obj E) J n),
      (∀ (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0}) (x : Sx E p U), ev β.1 p s h U x = ρ.app U s (ev α.1 p s h U x)) →
      c.app E n (CohomologyClass.mk α) = CohomologyClass.mk β := by
    refine ⟨theOp hB hM hD ρ, fun E n α β h => ?_⟩
    change CohomologyClass.mk (img hB hM hD ρ α) = CohomologyClass.mk β
    rw [img_eq hB hM hD ρ α β h]
  exact pick_spec hc E n α β h
end LateralTheory.EtaleFoundations
