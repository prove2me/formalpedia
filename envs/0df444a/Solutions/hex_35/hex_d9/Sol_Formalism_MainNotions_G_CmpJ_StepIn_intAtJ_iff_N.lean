-- Prove2me | solution 1 for Formalism.MainNotions.G.CmpJ.StepIn.intAtJ_iff_N
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T02:01:25.453853+00:00
-- url     : https://prove2.me/submissions/71272cfd-4d65-4ea2-8d22-4d7fa00c6514

import Definitions.hex_d1.hex_bf.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_StepIn
import Definitions.hex_12.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ChartComparison_IntAtJIffN
import Theorems.hex_b8.hex_9f.Thm_Formalism_MainNotions_G_CmpJ_val_tw_iff
import Theorems.hex_16.hex_07.Thm_Formalism_MainNotions_G_CmpJ_StepIn_sTw_ne
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_21.hex_35.Thm_Formalism_L2_G_Cmp_intSpan_smul
import Theorems.hex_04.hex_c0.Thm_Formalism_MainNotions_G_CmpJ_StepIn_kTw_ne
import Theorems.hex_64.hex_ff.Thm_Formalism_MainNotions_G_CmpJ_atInf_det_unit
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CmpJ
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG NumberField IsDedekindDomain Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {u : D.what₂.Word} {C : ColumnChain D.R D.what₂.Tau (D.hcW u)} {A : ColumnsAtT D.R C} {P : PeriodMap D.R C}
  {M : MemberForms D.what₂.LL D.what₂.embLL D.what₂.places D.what₂.Tau (D.hcW u) C A P} {p : ℕ}
  {i : ℕ} {hi : i ≤ D.R.m} {G : GAtP p} (S : StepIn M i hi G)
open Formalism.MainNotions.G.CmpJ.StepIn
variable {S}
set_option maxHeartbeats 1000000
namespace Formalism.MainNotions.G.CmpJ.StepIn
theorem _root_.solution (w : D.what₂.places.Pl) (β : S.Ch) (hU : S.TwUnit w β) (x : (M.lat i).V) (cl : {c // S.chOf c = β}) :
    S.IntAtJ w β x cl ↔ S.IntAtN w β x cl := by
  refine forall_congr' fun B' => forall_congr' fun hB => ?_
  obtain ⟨r, hr, hr', er⟩ := hU cl B' hB
  have key : ∀ (Q : MvPolynomial (D.what₂.Tau × Fin (D.R.N i) × Fin (D.R.N i)) ℂ) (z : Fr D i hi),
      M.emb i x cl.1 (S.eY.symm z) =
        fnOf _ (shiftOf (lamTG M i)) (atInf (embT D) (B'⁻¹ : GL (Fin (D.R.N i)) D.host.E).1) Q z ↔
      S.embN β x cl z = fnOf _ (shiftOf (M.lam i)) (atInf (embT D) (B'⁻¹ : GL (Fin (D.R.N i)) D.host.E).1)
        (D.what₂.embLL r • Q) z := by
    intro Q z
    rw [er]
    exact val_tw_iff (D.R.N_pos i) (S.kTw β) _ (S.kTw_ne β) (Units.ne_zero _) _ (M.lam i) (cTw D i) _
      (atInf_det_unit (embT D) B'⁻¹) Q z _
  have hr0 : D.what₂.embLL r ≠ 0 := by rw [er]; exact sTw_ne β cl B'
  constructor
  · rintro ⟨Q, hQ, h⟩
    refine ⟨D.what₂.embLL r • Q, intSpan_smul w (M.lam i) r hr hQ, fun z => (key Q z).1 ?_⟩
    rw [h, Equiv.apply_symm_apply]
  · rintro ⟨Q, hQ, h⟩
    refine ⟨D.what₂.embLL r⁻¹ • Q, intSpan_smul w (M.lam i) r⁻¹ hr' hQ, fun z' => ?_⟩
    have h1 := (key (D.what₂.embLL r⁻¹ • Q) (S.eY z')).2 (by
      rw [smul_smul, map_inv₀, mul_inv_cancel₀ hr0, one_smul]
      exact h _)
    rwa [Equiv.symm_apply_apply] at h1
end Formalism.MainNotions.G.CmpJ.StepIn
