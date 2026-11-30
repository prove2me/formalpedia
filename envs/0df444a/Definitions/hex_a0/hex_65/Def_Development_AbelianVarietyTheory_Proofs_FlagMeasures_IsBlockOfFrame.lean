-- Prove2me | Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T06:34:05.216522+00:00
-- url     : https://prove2.me/theorems/a06582c0-c8a2-4c67-837f-440a8acd5174
-- title:
--   Is Block Of Frame
-- statement:
--   Definitions and structural lemmas for Is Block Of Frame, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsBlockOfFrame.lean

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_00.hex_cc.Thm_Formalism_HermitianLatticeCounting_P_B_swap0
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_87.hex_2c.Thm_GlobalTheory_DegCnt_NFGeom_e_eq
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus


set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
namespace GlobalTheory.DegVol.TopLayer
open Formalism.HermitianLatticeCounting.P GlobalTheory.DegCnt.NFGeom GlobalTheory.DegCnt.PosJ
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
abbrev pr (a b : Fin r) : K := H.B (N.F.e a.castSucc) (N.F'.e b.castSucc)
theorem pr_lt {a b : Fin r} (h : pr N a b ≠ 0) : a.val < N.j ∧ b.val < N.j := by
  constructor
  · by_contra ha
    push Not at ha
    apply h
    show H.B (N.F.e a.castSucc) (N.F'.e b.castSucc) = 0
    rw [NFGeom.e_eq N a.castSucc (by simpa using ha), map_smul H.B, LinearMap.smul_apply, N.F'.iso, smul_zero]
  · by_contra hb
    push Not at hb
    apply h
    show H.B (N.F.e a.castSucc) (N.F'.e b.castSucc) = 0
    rw [N.same b.castSucc (by simpa using hb), LinearMap.map_smulₛₗ, N.F.iso, smul_zero]
def IsBlock (β : Fin r → ℕ) : Prop :=
  Monotone β ∧ (∀ a b : Fin r, N.j ≤ b.val → (β a = β b ↔ N.j ≤ a.val)) ∧ (∀ a b, pr N a b ≠ 0 → β a = β b) ∧
    ∀ a b a' b', pr N a b ≠ 0 → pr N a' b' ≠ 0 → β b = β b' → (b = b' → a = a') ∧ (b < b' → a' < a)
variable {N}
variable (N)
def IsDual (c : Fin r) (d : V) : Prop :=
  (N.j ≤ c.val ∧ d = N.ist c) ∨ ∃ p, pr N c p ≠ 0 ∧ d = (star (pr N c p))⁻¹ • N.F'.e p.castSucc
variable {N}
theorem IsDual.e {β : Fin r → ℕ} (hβ : IsBlock N β) {c : Fin r} {d : V} (h : IsDual N c d) (a : Fin r) :
    H.B (N.F.e a.castSucc) d = if a = c then 1 else 0 := by
  rcases h with ⟨hc, rfl⟩ | ⟨p, hp, rfl⟩
  · exact N.ist_e a c hc
  · rw [LinearMap.map_smulₛₗ, map_inv₀, starRingEnd_apply, star_star, smul_eq_mul]
    split_ifs with hac
    · subst hac
      exact inv_mul_cancel₀ hp
    · have h0 : H.B (N.F.e a.castSucc) (N.F'.e p.castSucc) = 0 := by
        by_contra hne
        obtain ⟨_, _, _, h4⟩ := hβ
        exact hac ((h4 a p c p hne hp rfl).1 rfl)
      rw [h0, mul_zero]
theorem IsDual.ist {c : Fin r} {d : V} (h : IsDual N c d) (a : Fin r) (ha : N.j ≤ a.val) :
    H.B (N.ist a) d = 0 := by
  rcases h with ⟨hc, rfl⟩ | ⟨p, hp, rfl⟩
  · exact N.ist_iso a c ha hc
  · rw [LinearMap.map_smulₛₗ]
    have hp' := (pr_lt N hp).2
    have h0 : H.B (N.ist a) (N.F'.e p.castSucc) = 0 := by
      rw [← H.herm (N.F'.e p.castSucc) (N.ist a), N.ist_e' p a hp' ha, star_zero]
    rw [h0, smul_zero]
section Lat
variable [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (N) (L : Submodule (𝓞 K) V)
variable {N L}
end Lat
variable [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {L : Submodule (𝓞 K) V}
def elem (H : HermSpace K V) (x v : V) (hx : H.B x x = 0) (hv : H.B v v = 0) (h : H.B x v = 0) : V ≃ₗ[K] V :=
  LinearEquiv.ofLinear (LinearMap.id + xv H x v) (LinearMap.id - xv H x v)
    (by ext y; simp [xv, hx, hv, h, B_swap0 H h]) (by ext y; simp [xv, hx, hv, h, B_swap0 H h])
end GlobalTheory.DegVol.TopLayer


