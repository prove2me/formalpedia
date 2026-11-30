-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.LeafPurRed_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:13.190455+00:00
-- url     : https://prove2.me/submissions/253f70e0-e641-43dd-8222-c3777c57c1d5

import Definitions.hex_b9.hex_e0.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurPf
import Definitions.hex_bf.hex_ff.Def_Development_EtaleCohomology_CohomologicalPurity_LeafPurRedPf
import Theorems.hex_1a.hex_af.Thm_LateralTheory_CohomologicalPurity_PurRedPf_inv_red
import Theorems.hex_ee.hex_6a.Thm_LateralTheory_CohomologicalPurity_PurRedPf_redS_coe
import Theorems.hex_4d.hex_a3.Thm_LateralTheory_CohomologicalPurity_PurRedPf_Hs_inv_red
import Theorems.hex_fb.hex_7d.Thm_LateralTheory_CohomologicalPurity_PurRedPf_purT_eq
import Theorems.hex_a6.hex_08.Thm_LateralTheory_CohomologicalPurity_PurRedPf_act_fcl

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
open PurPf PurRedPf
namespace LateralTheory.CohomologicalPurity
theorem _root_.solution : EtalePurityReduction := by
  intro hH hCl d T q _ P hq r hrq n i a
  have hq0 : q ≠ 0 := NeZero.ne q
  have hr0 : r ≠ 0 := by rintro rfl; exact hq0 (zero_dvd_iff.mp hrq)
  have : NeZero r := ⟨hr0⟩
  have hru : IsUnit (r : Γ(P.X, ⊤)) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hrq) hq
  rw [purT_eq T r P hru, purT_eq T q P hq, GlobalTheory.EtC.pull_red, inv_red q r _ n i (((T P).ok q hq).1 i n) (((T P).ok r hru).1 i n), act_fcl hH hCl T q P hq r hrq, Hs.inv_red q r _ _ _, redS_coe]
end LateralTheory.CohomologicalPurity
