-- Prove2me | solution 1 for GlobalTheory.Mem.HostFrames.log_add_rpow_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:27:49.829487+00:00
-- url     : https://prove2.me/submissions/74c7e7a4-52ee-4a65-85d3-e2f3ef6511b3

import Mathlib
import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_76.hex_17.Def_Formalism_LocalToGlobal_IndefiniteReal_IsFDiagIffDiagonal
import Definitions.hex_11.hex_6e.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_FramesExistOfDiagonalTypePlaces
import Definitions.hex_1a.hex_57.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalFrameClauses
import Definitions.hex_92.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmQuadraticFormEqAlternatingForm
import Definitions.hex_32.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSpacesOfOver
import Definitions.hex_3a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardLatticesDiagonal
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_64.hex_44.Thm_PI_PoleLengthCount_bound
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.HostFrames
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.FrobeniusOrbits Formalism.L2.Host Formalism.BasicNotions.TH Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mem.HostFrames
theorem _root_.solution (eps : ℝ) (he : 0 < eps) :
    ∃ x0 : ℝ, ∀ x : ℝ, x0 ≤ x → 24 * Real.log x + x ^ (eps / 3) ≤ x ^ eps := by
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ (1 / 48) * ‖x ^ eps‖ :=
    (isLittleO_log_rpow_atTop he).bound (by norm_num)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 2 ≤ x ^ (2 * eps / 3) :=
    (tendsto_rpow_atTop (by positivity : 0 < 2 * eps / 3)).eventually_ge_atTop 2
  obtain ⟨x0, h⟩ := Filter.eventually_atTop.1 (h1.and (h2.and (Filter.eventually_gt_atTop 1)))
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨a1, a2, a3⟩ := h x hx
  have hx0 : 0 < x := by linarith
  have p1 : 0 < x ^ eps := Real.rpow_pos_of_pos hx0 _
  have p3 : 0 < x ^ (eps / 3) := Real.rpow_pos_of_pos hx0 _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos p1] at a1
  have e : x ^ eps = x ^ (eps / 3) * x ^ (2 * eps / 3) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have b1 : 2 * x ^ (eps / 3) ≤ x ^ eps := by
    rw [e]; nlinarith
  have b2 := (le_abs_self _).trans a1
  linarith
end GlobalTheory.Mem.HostFrames
