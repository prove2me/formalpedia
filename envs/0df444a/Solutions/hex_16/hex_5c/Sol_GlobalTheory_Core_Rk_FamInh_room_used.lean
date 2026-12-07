-- Prove2me | solution 1 for GlobalTheory.Core.Rk.FamInh.room_used
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:36.619796+00:00
-- url     : https://prove2.me/submissions/d5d99476-df8a-4f38-b0e8-4c25ce4052df

import Mathlib
import Definitions.hex_4c.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RealisedChainTorusEq
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore
import Definitions.hex_1b.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership
import Definitions.hex_e7.hex_7d.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowGat
import Definitions.hex_8d.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZRowW
import Definitions.hex_bc.hex_11.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyRecordOfLocStage
import Definitions.hex_54.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DvdOfEqMulIntegral
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RankConditionRankOneIffEqZero
import Theorems.hex_dd.hex_14.Thm_GlobalTheory_Core_Rk_FamInh_exists_lvP
import Theorems.hex_59.hex_45.Thm_GlobalTheory_Core_Rk_FamInh_fam_over
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_db.hex_ac.Thm_P2M_Formalism_BasicNotions_Examples__atTToy_Tstar_eq_caf4d7092fff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ NumberField Module
open GlobalTheory.Core.Rk.FamInh
variable (p : LvP)
namespace GlobalTheory.Core.Rk.FamInh
theorem _root_.solution {ε : ℝ} (hε : 0 ≤ ε) :
    (∃ (F : Pts) (Tr : ℝ → D7 → Prop), F.RKRoomOver Tr ε ∧ ¬ F.RKWin ∧ ∀ x i u D' u', Tr x D' →
      (1 + 1 / (((F.D x i).R.f : ℝ) * (F.D x i).R.k)) * ((F.D x i).mem u).A.Xu < ((D'.mem u').A.T : ℝ)) ∧
    (∃ (F : Pts) (Tr : ℝ → D7 → Prop), F.RKRoomOver Tr ε ∧ ¬ F.RKWin ∧ ∀ x i u D' u', Tr x D' →
      ((D'.mem u').A.T : ℝ) < ((F.D x i).mem u).A.Tstar) := by
  obtain ⟨p, -⟩ := exists_lvP 0
  obtain ⟨p', hp⟩ := exists_lvP (max p.T ⌈(1 + 1 / ((R0.f : ℝ) * R0.k)) * xOf p⌉₊)
  refine ⟨⟨fam p (fun _ => 0) 0, cls p' 0 1, fam_over p p' 0 hε, (fam_zero p _ ε).2.1, ?_⟩,
    ⟨fam p' (fun _ => 0) 0, cls p 0 1, fam_over p' p 0 hε, (fam_zero p' _ ε).2.1, ?_⟩⟩
  · rintro x i u D' u' ⟨t, rfl⟩
    exact lt_of_le_of_lt (Nat.le_ceil ((1 + 1 / ((R0.f : ℝ) * R0.k)) * xOf p))
      (show _ < (p'.T : ℝ) by exact_mod_cast lt_of_le_of_lt (le_max_right _ _) hp)
  · rintro x i u D' u' ⟨t, rfl⟩
    exact lt_of_lt_of_eq (show (p.T : ℝ) < p'.T by exact_mod_cast lt_of_le_of_lt (le_max_left _ _) hp)
      (atTToy_Tstar_eq Tau0 p'.T).symm
end GlobalTheory.Core.Rk.FamInh
