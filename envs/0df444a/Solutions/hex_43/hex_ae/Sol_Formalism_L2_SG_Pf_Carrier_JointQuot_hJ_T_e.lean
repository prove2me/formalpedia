-- Prove2me | solution 1 for Formalism.L2.SG.Pf.Carrier.JointQuot.hJ_T_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:44.753874+00:00
-- url     : https://prove2.me/submissions/dd4799f4-ec48-4595-99ce-8bb454a52031

import Mathlib
import Definitions.hex_c4.hex_fc.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotGeo
import Definitions.hex_57.hex_4c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStRel
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_c0.hex_34.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_InfCut
import Definitions.hex_6b.hex_3f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_CarrierJointQuotStVGeo
import Theorems.hex_16.hex_a3.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_fam_castSucc
import Theorems.hex_f1.hex_bf.Thm_Formalism_L2_SG_Pf_Carrier_JointQuot_flag_expand
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_7f.hex_9f.Thm_P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_add_r__90dc65ed52f7
import Theorems.hex_7a.hex_3e.Thm_P2M_Formalism_L2_SG_Pf_Carrier_JointQuot_hJ_sum_r__3586855989d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Carrier Formalism.L2.SG.Pf.Carrier.JointQuot
open Formalism.L2.SG.RealObj
variable {D : D7}
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {n r : ℕ} (ε : Fin n → Bool)
namespace Formalism.L2.SG.Pf.Carrier.JointQuot
theorem _root_.solution (e f : Fin r → Fin n → ℂ) (z' : Fin n → ℂ)
    (hfe : ∀ a b, Formalism.L2.SG.HidaSetting.hJ ε (f a) (e b) = if b = a then 1 else 0)
    (hfz' : ∀ a, Formalism.L2.SG.HidaSetting.hJ ε (f a) z' = 0) (T : Matrix (Fin n) (Fin n) ℂ)
    (hT : Formalism.L2.SG.HidaSetting.InS e z' T) (a c : Fin r) :
    Formalism.L2.SG.HidaSetting.hJ ε (f a) (T *ᵥ e c) = (if c = a then 1 else 0) +
      (if a.castSucc < c.castSucc then Formalism.L2.SG.HidaSetting.hJ ε (f a) (T *ᵥ e c) else 0) := by
  have h := flag_expand ε e f z' hfe hfz' T hT c.castSucc
  rw [fam_castSucc] at h
  have h2 := congrArg (Formalism.L2.SG.HidaSetting.hJ ε (f a)) h
  rw [hJ_add_r', hJ_sum_r', hfe] at h2
  rw [Finset.sum_eq_single a] at h2
  · rw [hfe, if_pos rfl, mul_one] at h2
    exact h2
  · intro d _ hda; rw [hfe, if_neg hda, mul_zero]
  · intro h; exact absurd (Finset.mem_univ a) h
end Formalism.L2.SG.Pf.Carrier.JointQuot
