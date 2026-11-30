-- Prove2me | Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T03:49:13.746832+00:00
-- url     : https://prove2.me/theorems/12624288-93d7-4f9a-8ecb-3bae8b48300d
-- title:
--   Pr Cloud Add Pr Node
-- statement:
--   Definitions and structural lemmas for Pr Cloud Add Pr Node, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/PrCloudAddPrNode.lean

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.Mom
variable {k r : ℕ}
def Setup (k r : ℕ) (c Ch : ℝ) (P : Mat k r) (lam : Fin (2 * r + k + 1) → ℝ) (bv h q : ℝ)
    (R : (Fin (2 * r + k + 1) → ℝ) → HRep k r) : Prop :=
  IsCayleyU k r (sgnCN k r) P ∧ IsShape k r lam bv ∧ IsRange k r lam c h q ∧
    Ch * (2 * r + 2 : ℝ) ^ (9 / 2 : ℝ) *
      (3 * (r + 1) * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + ((2 * r + k + 1 : ℕ) : ℝ) ^ 3) ≤ h ∧
    ∀ μ, InPP lam q μ → (R μ).IsDSAt P μ
def Standing (k r : ℕ) (c Ch Cg C₀ : ℝ) (P : Mat k r) (lam : Fin (2 * r + k + 1) → ℝ) (bv h q : ℝ)
    (R : (Fin (2 * r + k + 1) → ℝ) → HRep k r) : Prop :=
  1 ≤ k ∧ 0 < c ∧ 915 ≤ Ch ∧ 1 ≤ Cg ∧ 10 ^ 4 ≤ C₀ ∧ 0 ≤ q ∧ Setup k r c Ch P lam bv h q R ∧
    (∀ i j, i < j → Cg * (2 * r + 2 : ℝ) ^ 3 ≤ lam i - lam j) ∧ C₀ * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7 ≤ bv ∧
    ∀ μ, InPP lam (q + r + 2) μ → (R μ).IsDSAt P μ
structure Flag (k r : ℕ) where
  z : Fin (2 * r + k + 1) → ℂ
  u : Fin k → ℝ
  W : Type
  [nG : NormedAddCommGroup W]
  [iP : InnerProductSpace ℂ W]
  π : Mat k r → (W →L[ℂ] W)
  cψ : ℂ
  μG : Measure (Mt k r)
  μS : Measure (Mt k r)
  ν : Measure (Mt k r)
attribute [instance] Flag.nG Flag.iP
def Flag.Ok (F : Flag k r) (κ : ℝ) : Prop :=
  inWb k r F.z ∧ 0 < Tz k r F.z ∧ IsHCTypeW k r F.z F.u F.π ∧ 0 < κ ∧ ‖F.cψ‖ = 2 * κ ∧ IsMeasSG F.z F.μG F.μS F.ν
def Flag.Size (F : Flag k r) (lam : Fin (2 * r + k + 1) → ℝ) (bv b : ℝ) : Prop :=
  InterlaceS (by omega) F.u lam ∧ (∀ s, |lam s| ≤ b) ∧ (∀ i, |F.u i| ≤ b) ∧ bv ≤ b
def Flag.Iso (F : Flag k r) (A : HRep k r) (B : A.H → F.W) : Prop := A.IsIsoB F.z F.cψ F.π F.ν B
def el (I : Idx k r 1) : Fin (2 * r + k + 1) := I.1.orderEmbOfFin I.2 0
def nrm2 {H : Type} [NormedAddCommGroup H] {l : ℕ} (x : Idx k r l → H) : ℝ := ∑ I, ‖x I‖ ^ 2
def HRep.EE (A : HRep k r) (P : Mat k r) (x : Idx k r 1 → A.H) : Idx k r 1 → A.H :=
  fun b => -∑ c, A.E P (el b) (el c) (x c)
def HRep.EEd (A : HRep k r) (P : Mat k r) (x : Idx k r 1 → A.H) : Idx k r 1 → A.H :=
  fun b => -A.E P (el b) (el b) (x b)
def HRep.EEo (A : HRep k r) (P : Mat k r) (x : Idx k r 1 → A.H) : Idx k r 1 → A.H :=
  fun b => -∑ c ∈ univ.erase b, A.E P (el b) (el c) (x c)
def xS (μ : Fin (2 * r + k + 1) → ℝ) (s : Idx k r 1) : ℝ := -μ (el s) + (1 - ((2 * r + k + 1 : ℕ) : ℝ)) / 2
def VV (R : (Fin (2 * r + k + 1) → ℝ) → HRep k r) (P : Mat k r) (μ : Fin (2 * r + k + 1) → ℝ)
    (p : ∀ I : Idx k r 1, (Idx k r 1 → (R μ).H) → (R (μ + wtI true I)).H) (j : ℕ) : Set (Idx k r 1 → (R μ).H) :=
  {x | (R μ).SmT x ∧ ∀ s, p s x ∈ (R (μ + wtI true s)).filt P μ (j + 1)}
section Proj
variable (R : (Fin (2 * r + k + 1) → ℝ) → HRep k r) (μ : Fin (2 * r + k + 1) → ℝ)
  (ι : ∀ I : Idx k r 1, (R (μ + wtI true I)).H → Idx k r 1 → (R μ).H)
  (p : ∀ I : Idx k r 1, (Idx k r 1 → (R μ).H) → (R (μ + wtI true I)).H)
def prS (s : Idx k r 1) (x : Idx k r 1 → (R μ).H) : Idx k r 1 → (R μ).H := ι s (p s x)
def prCloud (x : Idx k r 1 → (R μ).H) : Idx k r 1 → (R μ).H :=
  ∑ s ∈ univ.filter (fun s : Idx k r 1 => (el s).val < k - 1), prS R μ ι p s x
def prNode (x : Idx k r 1 → (R μ).H) : Idx k r 1 → (R μ).H :=
  ∑ s ∈ univ.filter (fun s : Idx k r 1 => ¬ (el s).val < k - 1), prS R μ ι p s x
variable {R μ ι p}
end Proj
def HypJ (k r : ℕ) (bv : ℝ) (j : ℕ) : Prop :=
  ((j : ℝ) + 2) * (8704 * ((2 * r + k + 1 : ℕ) : ℝ)) ≤ bv ∧ 8704 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 ≤ bv
def bStar {n : ℕ} (μ : Fin n → ℝ) : ℝ := ‖μ‖ + n
def offBound {n : ℕ} (μ : Fin n → ℝ) (j : ℕ) : ℝ := 8 * (bStar μ + j) * ((n : ℝ) ^ 2 + j)
def QQ (r : ℕ) (bv : ℝ) : ℝ := 4 + 9 * (2 * r + 2 : ℝ) * (6 * bv) ^ (2 * (2 * r + 2) - 2)
def HRep.expect (A : HRep k r) {W : Type} [NormedAddCommGroup W] (ν : Measure (Mt k r)) (B : A.H → W)
    (φ : Mat k r → ℝ) (w : A.H) : ℝ≥0∞ := A.mass ν B φ w / ‖w‖ₑ ^ 2
def MomFirst (A : HRep k r) (F : Flag k r) (B : A.H → F.W) (H : ℝ) (q : ℕ) (w : A.H) : Prop :=
  A.mass F.ν B (fun g => lA k r F.z g 0 ^ (2 * q)) w ≤ ENNReal.ofReal (H ^ (2 * q)) * ‖w‖ₑ ^ 2
def MomRatio (A : HRep k r) (F : Flag k r) (B : A.H → F.W) (μ : Fin (2 * r + k + 1) → ℝ) (κ : ℝ) (j q : ℕ)
    (w : A.H) : Prop :=
  ∀ a : Fin r, A.mass F.ν B (fun g => (lA k r F.z g a.succ / lA k r F.z g a.castSucc) ^ (2 * q)) w ≤
    ENNReal.ofReal ((3 * ((2 * r + k + 1 : ℕ) : ℝ) * (bStar μ + j + 2 * q) / κ) ^ (2 * q)) * ‖w‖ₑ ^ 2
def MomAll (A : HRep k r) (F : Flag k r) (B : A.H → F.W) (H : ℝ) (q : ℕ) (w : A.H) : Prop :=
  (∀ a, A.mass F.ν B (fun g => lA k r F.z g a ^ (2 * q)) w ≤ ENNReal.ofReal (H ^ (2 * q)) * ‖w‖ₑ ^ 2 ∧
    A.mass F.ν B (fun g => (lA k r F.z g a)⁻¹ ^ (2 * q)) w ≤ ENNReal.ofReal (H ^ (2 * q)) * ‖w‖ₑ ^ 2) ∧
  ∀ t : ℝ, 0 < t → A.mass F.ν B (Set.indicator {g | ∃ a, t * H ≤ max (lA k r F.z g a) (lA k r F.z g a)⁻¹} 1) w ≤
    ENNReal.ofReal ((2 * r + 2 : ℝ) * (t ^ (2 * q))⁻¹) * ‖w‖ₑ ^ 2
def MomProd (A : HRep k r) (F : Flag k r) (B : A.H → F.W) (H : ℝ) {l : ℕ} (hl : l ≤ r + 1) (q : ℕ) (w : A.H) : Prop :=
  A.mass F.ν B (fun g => (∏ a : Fin l, lA k r F.z g (Fin.castLE hl a)) ^ (2 * q)) w ≤
    ENNReal.ofReal (H ^ (2 * q * l)) * ‖w‖ₑ ^ 2
section Conseq
variable {c Ch Cg C₀ bv h q : ℝ} {P : Mat k r} {lam μ : Fin (2 * r + k + 1) → ℝ}
  {R : (Fin (2 * r + k + 1) → ℝ) → HRep k r}
namespace Standing
end Standing
end Conseq
example : bStar ![(1 : ℝ), -3] = 5 := by
  have : ‖![(1 : ℝ), -3]‖ = 3 := by
    refine le_antisymm ((pi_norm_le_iff_of_nonneg (by norm_num)).2 fun i => by fin_cases i <;> simp) ?_
    simpa using norm_le_pi_norm ![(1 : ℝ), -3] 1
  rw [bStar, this]; norm_num
example : QQ 0 1 = 652 := by norm_num [QQ]
example : HypJ 1 0 (10 ^ 5) 3 ∧ ¬ HypJ 1 0 (10 ^ 5) 4 := by norm_num [HypJ]
example (μ : Fin (2 * 0 + 1 + 1) → ℝ) (s : Idx 1 0 1) : xS μ s = -μ (el s) - 1 / 2 := by
  unfold xS; norm_num; ring
end GlobalTheory.Mom


