-- Prove2me | solution 1 for PositivityTheory.LocInh.frob_tilt_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:00:50.070798+00:00
-- url     : https://prove2.me/submissions/137624d3-a257-4611-8bcd-f22e1dba789c

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_77.hex_ce.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FrobAinfMapFrobenius
import Theorems.hex_52.hex_6c.Thm_PositivityTheory_LocInh_frob_root_eq
import Theorems.hex_1d.hex_a6.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_coeff_ofCompatible
import Theorems.hex_c1.hex_f0.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_preTilt_ext
import Theorems.hex_89.hex_cb.Thm_GroundTheory_PAdicHodge_IsPerfectoidField_untilt_ofCompatible
import Theorems.hex_fe.hex_e8.Thm_GroundTheory_PAdicHodge_IsRegular_coe_basisOfIsAdmissible
import Theorems.hex_b9.hex_be.Thm_GroundTheory_PAdicHodge_coe_toInvariantRing
import Theorems.hex_42.hex_12.Thm_GroundTheory_PAdicHodge_normTrace_zero
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_3a.hex_ed.Thm_P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.IsRegular.coe_basisOfIsAdmissible
attribute [local simp] GroundTheory.PAdicHodge.coe_toInvariantRing
attribute [local simp] GroundTheory.PAdicHodge.normTrace_zero
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTraceF__apply_b99e2e848285
attribute [local simp] P2M_GroundTheory_PAdicHodge_normTrace__apply_81a03c79b867



set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]
namespace PositivityTheory.LocInh
theorem _root_.solution {c : ℂ_[l]} {m : ℕ} (hm : 0 < m) (hc : m.Coprime l)
    (x : PreTilt ↥(normInteger ℂ_[l]) l) (y : ℕ → ↥(normInteger ℂ_[l]))
    (h1 : ∀ k, (y k : ℂ_[l]) ^ (l ^ k) = c) (h2 : ∀ k, y k ^ m = 1)
    (h3 : ∀ k, PreTilt.coeff k x = Ideal.Quotient.mk _ (y k)) :
    x ^ m = 1 ∧ ((PreTilt.untilt x : ↥(normInteger ℂ_[l])) : ℂ_[l]) = c := by
  have h2' : ∀ k, (y k : ℂ_[l]) ^ m = 1 := fun k => by
    have := congrArg Subtype.val (h2 k)
    simpa using this
  have hy : ∀ n, y (n + 1) ^ l = y n := fun n => Subtype.ext (by
    rw [SubmonoidClass.coe_pow]
    refine frob_root_eq hm (hc.pow_right n) ?_ (h2' n) ?_
    · rw [← pow_mul, mul_comm, pow_mul, h2', one_pow]
    · rw [← pow_mul, ← pow_succ', h1, h1])
  have hx : x = IsPerfectoidField.ofCompatible l y hy := IsPerfectoidField.preTilt_ext l fun n => by
    rw [h3, IsPerfectoidField.coeff_ofCompatible]
  refine ⟨IsPerfectoidField.preTilt_ext l fun n => ?_, ?_⟩
  · rw [map_pow, h3, ← map_pow, h2, map_one, map_one]
  · rw [hx, IsPerfectoidField.untilt_ofCompatible, ← h1 0, pow_zero, pow_one]
end PositivityTheory.LocInh
