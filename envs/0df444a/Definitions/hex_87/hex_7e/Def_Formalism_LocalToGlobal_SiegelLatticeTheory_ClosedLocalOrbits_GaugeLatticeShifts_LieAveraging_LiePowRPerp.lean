-- Prove2me | Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T18:10:57.217936+00:00
-- url     : https://prove2.me/theorems/877e701c-5d7f-4cfe-9574-cf344919a4b0
-- title:
--   Lie Pow RPerp
-- statement:
--   Definitions and structural lemmas for Lie Pow RPerp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/LiePowRPerp.lean

import Mathlib
import Definitions.hex_17.hex_33.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEnds
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism.BasicNotions Formalism.MainNotions.S
namespace Formalism.L2.SG.NonRelPf
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
@[reducible] def qMod (S : HSpace E) : Module ℚ (Module.End E S.V) :=
  Module.compHom (Module.End E S.V) (algebraMap ℚ E)
attribute [local instance] qMod
section Xa
variable (F : FlagG S r T)
theorem Xa_zero : F.Xa 0 = ⊥ := by
  unfold FlagG.Xa
  simp
theorem Xa_ge {a : ℕ} (h : r ≤ a) : F.Xa a = F.X := by
  unfold FlagG.Xa FlagG.X
  have hu : {i : Fin r | i.1 < a} = Set.univ := Set.eq_univ_of_forall fun i => lt_of_lt_of_le i.2 h
  rw [hu, Set.image_univ]
end Xa
section Lie
variable {F : FlagG S r T} {Y : Module.End E S.V}
theorem lie_skew_pow (hY : Y ∈ F.LieN) (k : ℕ) (x y : S.V) :
    S.hT x ((Y ^ k) y) = (-1) ^ k * S.hT ((Y ^ k) x) y := by
  induction k generalizing x y with
  | zero => simp
  | succ k ih =>
    have h1 : (Y ^ (k + 1)) y = (Y ^ k) (Y y) := by rw [pow_succ, Module.End.mul_apply]
    have h2 : (Y ^ (k + 1)) x = Y ((Y ^ k) x) := by rw [pow_succ', Module.End.mul_apply]
    have h3 := hY.1 ((Y ^ k) x) y
    rw [h1, h2, ih, pow_succ]
    linear_combination ((-1 : E) ^ k) * h3
theorem lie_Xa (hY : Y ∈ F.LieN) {j : ℕ} (hj : j ≤ r) {x : S.V} (hx : x ∈ F.Xa j) : Y x ∈ F.Xa (j - 1) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [Xa_zero F] at hx
    rw [(Submodule.mem_bot E).1 hx, map_zero]
    exact Submodule.zero_mem _
  · exact hY.2.1 j hj0 hj x hx
theorem lie_pow_Xa (hY : Y ∈ F.LieN) (k : ℕ) {j : ℕ} (hj : j ≤ r) {x : S.V} (hx : x ∈ F.Xa j) :
    (Y ^ k) x ∈ F.Xa (j - k) := by
  induction k with
  | zero => simpa using hx
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ← Nat.sub_sub]
    exact lie_Xa hY (le_trans (Nat.sub_le j k) hj) ih
theorem lie_pow_r_X (hY : Y ∈ F.LieN) {x : S.V} (hx : x ∈ F.X) : (Y ^ r) x = 0 := by
  rw [← Xa_ge F (le_refl r)] at hx
  have h := lie_pow_Xa hY r le_rfl hx
  rw [Nat.sub_self, Xa_zero F] at h
  exact (Submodule.mem_bot E).1 h
theorem lie_pow_r_perp (hY : Y ∈ F.LieN) (y : S.V) : (Y ^ r) y ∈ perpS S F.X := by
  show ∀ x ∈ F.X, S.hT x ((Y ^ r) y) = 0
  intro x hx
  rw [lie_skew_pow hY, lie_pow_r_X hY hx, map_zero, LinearMap.zero_apply, mul_zero]
theorem lie_nilp (hY : Y ∈ F.LieN) : Y ^ (2 * r + 1) = 0 := by
  have hp : Y ^ (2 * r + 1) = Y ^ r * Y * Y ^ r := by
    rw [← pow_succ, ← pow_add]
    congr 1
    omega
  apply LinearMap.ext
  intro v
  have h3 := lie_pow_r_X hY (hY.2.2 _ (lie_pow_r_perp hY v))
  rw [hp, Module.End.mul_apply, Module.End.mul_apply, LinearMap.zero_apply]
  exact h3
end Lie
section Exp
variable {F : FlagG S r T} {Y : Module.End E S.V} (s : E)
def nexp (Y : Module.End E S.V) (s : E) : Module.End E S.V := IsNilpotent.exp (s • Y)
theorem sY_nilp (hY : Y ∈ F.LieN) : (s • Y) ^ (2 * r + 1) = 0 := by
  rw [smul_pow, lie_nilp hY, smul_zero]
theorem sY_isNilp (hY : Y ∈ F.LieN) : IsNilpotent (s • Y) := ⟨2 * r + 1, sY_nilp s hY⟩
variable {s}
theorem nexp_mul_neg (hY : Y ∈ F.LieN) : nexp Y s * nexp Y (-s) = 1 := by
  letI : Algebra ℚ (Module.End E S.V) := Algebra.compHom (Module.End E S.V) (algebraMap ℚ E)
  have hc : Commute (s • Y) ((-s) • Y) := ((Commute.refl Y).smul_left s).smul_right (-s)
  have key := IsNilpotent.exp_add_of_commute hc (sY_isNilp s hY) (sY_isNilp (-s) hY)
  have h0 : s • Y + (-s) • Y = 0 := by rw [neg_smul, add_neg_cancel]
  rw [h0, IsNilpotent.exp_zero] at key
  exact key.symm
theorem nexp_neg_mul (hY : Y ∈ F.LieN) : nexp Y (-s) * nexp Y s = 1 := by
  have h := nexp_mul_neg (s := -s) hY
  rwa [neg_neg] at h
def nexpE (hY : Y ∈ F.LieN) (s : E) : S.V ≃ₗ[E] S.V :=
  LinearEquiv.ofLinear (nexp Y s) (nexp Y (-s)) (nexp_mul_neg hY) (nexp_neg_mul hY)
end Exp
end Formalism.L2.SG.NonRelPf


