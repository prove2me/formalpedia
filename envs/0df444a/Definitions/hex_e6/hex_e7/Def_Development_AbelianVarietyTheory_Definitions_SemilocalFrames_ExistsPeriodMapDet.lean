-- Prove2me | Definitions.hex_e6.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsPeriodMapDet
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsPeriodMapDet
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T22:48:37.829731+00:00
-- url     : https://prove2.me/theorems/e6e76311-61f9-58de-9144-16c8fe46092a
-- title:
--   Exists Period Map Det
-- statement:
--   Definitions and structural lemmas for Exists Period Map Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/ExistsPeriodMapDet.lean

import Mathlib
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Definitions.hex_ea.hex_87.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BaseVectorTEqOne
import Definitions.hex_ee.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MatrixOfBesselTwoSidedAction
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_70.Thm_Formalism_REAL_rhoStd
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
def TensorDec : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ (dual : Bool) (l : ℕ), l ≤ r + 1 → ∀ μ, InPP lam q μ → (∀ I : Idx k r l, InPP lam q (μ + wtI dual I)) →
      ∃ ι p, IsTensDec R dual P l μ ι p
def LowestK : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ, IsCayleyU k r (sgnCN k r) P → IsHCParam μ → A.IsDSAt P μ →
    IsKTypeOf (sgnCN k r) (A.onJ P) (lowK (sgnCN k r) μ) (A.iso P (lowK (sgnCN k r) μ)) ∧
    ∀ a b, a < b → sgnCN k r a ≠ sgnCN k r b → A.iso P (lowK (sgnCN k r) μ - Formalism.REAL.root a b) = ⊥
def KFinAction : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ, IsCayleyU k r (sgnCN k r) P → IsHCParam μ → A.IsDSAt P μ →
    (∀ v, IsKFinHpk (k := k) (r := r) A.σ v → v ∈ smoothVecs (k := k) (r := r) A.σ ∧
      ∀ a b, IsKFinHpk (k := k) (r := r) A.σ (A.E P a b v)) ∧
    (∀ a b (t : ℂ), ∀ v ∈ smoothVecs (k := k) (r := r) A.σ, ∀ w ∈ smoothVecs (k := k) (r := r) A.σ,
      A.E P a b v ∈ smoothVecs (k := k) (r := r) A.σ ∧ A.E P a b (t • v + w) = t • A.E P a b v + A.E P a b w ∧
      ⟪A.E P a b v, w⟫_ℂ = (if sgnCN k r a = sgnCN k r b then 1 else -1) * ⟪v, A.E P b a w⟫_ℂ) ∧
    (∀ a b c d, ∀ v ∈ smoothVecs (k := k) (r := r) A.σ,
      A.E P a b (A.E P c d v) - A.E P c d (A.E P a b v) =
        (if b = c then A.E P a d v else 0) - (if d = a then A.E P c b v else 0)) ∧
    (∀ ν, FiniteDimensional ℂ (A.iso P ν) ∧ ∀ v ∈ A.iso P ν, IsKFinHpk (k := k) (r := r) A.σ v) ∧
    (∀ ν ν', ν ≠ ν' → ∀ v ∈ A.iso P ν, ∀ w ∈ A.iso P ν', ⟪v, w⟫_ℂ = 0) ∧
    ∀ v, IsKFinHpk (k := k) (r := r) A.σ v → v ∈ ⨆ ν, A.iso P ν
def CasimirValues : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ, IsCayleyU k r (sgnCN k r) P → IsHCParam μ → A.IsDSAt P μ →
    (∀ v ∈ smoothVecs (k := k) (r := r) A.σ, ∑ a, ∑ b, A.E P a b (A.E P b a v) =
      ((Formalism.REAL.nsq μ - Formalism.REAL.nsq (rhoStd (2 * r + k + 1)) : ℝ) : ℂ) • v) ∧
    (∀ ν, ∀ v ∈ A.iso P ν, ∑ a, ∑ b, (if sgnCN k r a = sgnCN k r b then A.E P a b (A.E P b a v) else 0) =
      ((Formalism.REAL.nsq (ν + Formalism.REAL.rhoC (sgnCN k r)) - Formalism.REAL.nsq (Formalism.REAL.rhoC (sgnCN k r)) : ℝ) : ℂ) • v) ∧
    ∀ ω, ∀ v ∈ smoothVecs (k := k) (r := r) A.σ, IsWtOn (Formalism.REAL.Kset (sgnCN k r)) (A.onJ P) ω v →
      ∀ a, A.E P a a v = (ω a : ℂ) • v
def FiltStep : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ, IsCayleyU k r (sgnCN k r) P → IsHCParam μ → A.IsDSAt P μ →
    ∀ (μ₀ : Fin (2 * r + k + 1) → ℝ) (j : ℕ), FiniteDimensional ℂ (A.filt P μ₀ j) ∧ ∀ w ∈ A.filt P μ₀ j,
      IsKFinHpk (k := k) (r := r) A.σ w ∧ ∀ a b, A.E P a b w ∈ A.filt P μ₀ (j + 2)
def FiltSize : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ (bs : ℝ), IsCayleyU k r (sgnCN k r) P → IsHCParam μ → A.IsDSAt P μ →
    (∀ a, |μ a| + ((2 * r + k + 1 : ℕ) : ℝ) ≤ bs) → ∀ (j : ℕ), ∀ w ∈ A.filt P μ j,
      (∑ a, ∑ b ∈ univ.erase a, ‖A.E P a b w‖ ^ 2 ≤
        8 * (bs + j) * (((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + j) * ‖w‖ ^ 2) ∧
      (∀ a, ‖A.E P a a w‖ ≤ (bs + j) * ‖w‖) ∧
      (∑ a, ∑ b, ‖A.E P a b w‖ ^ 2 ≤ 9 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 2 * (bs + j) ^ 2 * ‖w‖ ^ 2) ∧
      ∀ q : ℕ, ∑ s : Fin q → Fin (2 * r + k + 1) × Fin (2 * r + k + 1), ‖A.Ew P (List.ofFn s) w‖ ^ 2 ≤
        (3 * ((2 * r + k + 1 : ℕ) : ℝ) * (bs + j + 2 * q)) ^ (2 * q) * ‖w‖ ^ 2
def SplitCasimir : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ μ, InPP lam (q - 1) μ → ∀ ι p, IsTensDec R true P 1 μ ι p →
      (∀ s, ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI true s)).σ,
        (R μ).EE P (ι s y) = ((-μ (el s) + (1 - ((2 * r + k + 1 : ℕ) : ℝ)) / 2 : ℝ) : ℂ) • ι s y) ∧
      ∀ j : ℕ, (∀ x : Idx k r 1 → (R μ).H, (∀ a, x a ∈ (R μ).filt P μ j) → x ∈ VV R P μ p j) ∧
        ∀ x ∈ VV R P μ p j, (∀ a, x a ∈ (R μ).filt P μ (j + 2)) ∧
          ∀ s, p s x ∈ (R (μ + wtI true s)).filt P (μ + wtI true s) (j + 2)
def ProjNorms : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ μ, InPP lam (q - 1) μ → ∀ ι p, IsTensDec R true P 1 μ ι p → ∀ j, HypJ k r bv j → ∀ x ∈ VV R P μ p j,
      nrm2 (∑ s ∈ univ.filter (fun s : Idx k r 1 => (el s).val < k - 1), ι s (p s x)) ≤ (18 / 13) ^ 2 * nrm2 x ∧
      ∀ s : Idx k r 1, k - 1 ≤ (el s).val → nrm2 (ι s (p s x)) ≤ (3 * (6 * bv) ^ (2 * r + 1)) ^ 2 * nrm2 x
def FormNormal : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ (dual : Bool) (l : ℕ), l ≤ r + 1 → ∀ μ, InPP lam q μ → (∀ I : Idx k r l, InPP lam q (μ + wtI dual I)) →
      (∃ ι p, IsTensDec R dual P l μ ι p) → ∃ ι p ep, IsTensDec R dual P l μ ι p ∧ IsHHNorm R dual l μ ι ep
def CloudSign : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ μ, InPP lam (q - 1) μ → ∀ ι p ep, IsTensDec R true P 1 μ ι p → IsHHNorm R true 1 μ ι ep →
      ∀ s : Idx k r 1, (el s).val < k - 1 → ep s = 1
def CompSum : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ μ, InPP lam (q - 1) μ → ∀ ι p ep, IsTensDec R true P 1 μ ι p → IsHHNorm R true 1 μ ι ep →
      ∀ j, HypJ k r bv j → ∀ x ∈ VV R P μ p j, ∑ s, ‖p s x‖ ^ 2 ≤ (6 * bv) ^ (2 * (2 * r + 2)) * nrm2 x
def BesselOne : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ (F : Flag k r) (κ : ℝ), IsCayleyU k r (sgnCN k r) P → IsHCParam μ →
    A.IsDSAt P μ → F.Ok κ → ∀ B₁ B₂ : A.H → F.W, IsBesselMapSm F.z (psi k r F.z F.cψ) A.σ F.π B₁ →
      IsBesselMapSm F.z (psi k r F.z F.cψ) A.σ F.π B₂ → (∃ v ∈ smoothVecs (k := k) (r := r) A.σ, B₂ v ≠ 0) →
      ∃ a : ℂ, ∀ v ∈ smoothVecs (k := k) (r := r) A.σ, B₁ v = a • B₂ v
def IsoOrth : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A A' : HRep k r) μ μ' (F : Flag k r) (κ : ℝ), IsCayleyU k r (sgnCN k r) P →
    IsHCParam μ → IsHCParam μ' → μ ≠ μ' → A.IsDSAt P μ → A'.IsDSAt P μ' → F.Ok κ → ∀ B B', F.Iso A B → F.Iso A' B' →
      ∀ w ∈ smoothVecs (k := k) (r := r) A.σ, ∀ w' ∈ smoothVecs (k := k) (r := r) A'.σ,
        ∫ x, ⟪B (A.σ (Matrix.of x) w), B' (A'.σ (Matrix.of x) w')⟫_ℂ ∂F.ν = 0 ∧
        Integrable (fun x => ⟪B (A.σ (Matrix.of x) w), B' (A'.σ (Matrix.of x) w')⟫_ℂ) F.ν
def SummandIso : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q : ℝ) R, Setup k r c Ch P lam bv h q R →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → ∀ (dual : Bool) (l : ℕ) (hl : l ≤ r + 1) μ, InPP lam q μ →
      (∀ I : Idx k r l, InPP lam q (μ + wtI dual I)) → ∀ ι p, IsTensDec R dual P l μ ι p → ∀ B, F.Iso (R μ) B →
      ∀ I, (∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ, omB dual P F.z hl B (ι I y) = 0) ∨
        ∃ (BI : (R (μ + wtI dual I)).H → F.W) (β : ℂ), F.Iso _ BI ∧
          ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ, omB dual P F.z hl B (ι I y) = β • BI y
def PieriBound : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q b : ℝ) R, Setup k r c Ch P lam bv h q R →
    8704 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 ≤ bv → ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → F.Size lam bv b →
    ∀ μ, InPP lam (q - 1) μ → ∀ ι p ep, IsTensDec R true P 1 μ ι p → IsHHNorm R true 1 μ ι ep → ∀ B, F.Iso (R μ) B →
      ∀ s (Bs : (R (μ + wtI true s)).H → F.W) (β : ℂ), F.Iso _ Bs →
        (∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI true s)).σ,
          omB true P F.z (by omega : 1 ≤ r + 1) B (ι s y) = β • Bs y) → ‖β‖ ^ 2 ≤ Amax r (Tz k r F.z) κ b 4
def MomentA : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q₀ b : ℝ) R, Setup k r c Ch P lam bv h q₀ R →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → F.Size lam bv b → ∀ (j q : ℕ) μ, InPP lam (q₀ - q) μ → HypJ k r bv (j + 2 * q) →
      ∀ B, F.Iso (R μ) B → ∀ w ∈ (R μ).filt P μ j,
        (R μ).mass F.ν B (fun g => lA k r F.z g 0 ^ (2 * q)) w ≤
          ENNReal.ofReal (H0 k r (Tz k r F.z) κ b 4 bv ^ (2 * q)) * ‖w‖ₑ ^ 2
def MomentB : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ (bs : ℝ) (F : Flag k r) (κ : ℝ), IsCayleyU k r (sgnCN k r) P →
    IsHCParam μ → A.IsDSAt P μ → (∀ a, |μ a| + ((2 * r + k + 1 : ℕ) : ℝ) ≤ bs) → F.Ok κ → ∀ B, F.Iso A B →
      ∀ (j q : ℕ) (a : Fin r), ∀ w ∈ A.filt P μ j,
        A.mass F.ν B (fun g => (lA k r F.z g a.succ / lA k r F.z g a.castSucc) ^ (2 * q)) w ≤
          ENNReal.ofReal ((3 * ((2 * r + k + 1 : ℕ) : ℝ) * (bs + j + 2 * q) / κ) ^ (2 * q)) * ‖w‖ₑ ^ 2
def MomentCor : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q₀ b : ℝ) R, Setup k r c Ch P lam bv h q₀ R →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → F.Size lam bv b → 1 ≤ Tz k r F.z → ∀ (j q : ℕ) μ B, F.Iso (R μ) B →
      ∀ w ∈ (R μ).filt P μ j,
        (InPP lam (q₀ - ((r + 1) * q : ℕ)) μ → HypJ k r bv (j + 2 * ((r + 1) * q)) →
          MomAll (R μ) F B (H1 k r (Tz k r F.z) κ b 4 bv) q w) ∧
        ∀ (l : ℕ) (hl : l ≤ r + 1), InPP lam (q₀ - ((r + 1) * l * q : ℕ)) μ → HypJ k r bv (j + 2 * ((r + 1) * l * q)) →
          MomProd (R μ) F B (H1 k r (Tz k r F.z) κ b 4 bv) hl q w
def LowAny : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ (F : Flag k r) (κ : ℝ), IsCayleyU k r (sgnCN k r) P → IsHCParam μ →
    A.IsDSAt P μ → F.Ok κ → ∀ B, F.Iso A B → ∀ φ : Mat k r → ℝ, Measurable (fun x : Mt k r => φ (Matrix.of x)) →
      (∀ g ∈ UH (Hpk k r), ∀ s ∈ Sset k r F.z, φ (s * g) = φ g) →
      (∀ g ∈ UH (Hpk k r), ∀ t ∈ UH (Hpk k r), t ∈ Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ → φ (g * t) = φ g) →
      ∀ w ∈ A.iso P (lowK (sgnCN k r) μ), ∀ w₀ ∈ A.iso P (lowK (sgnCN k r) μ), ‖w‖ = ‖w₀‖ →
        A.mass F.ν B φ w = A.mass F.ν B φ w₀
def MomentLow : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q₀ b : ℝ) R, Setup k r c Ch P lam bv h q₀ R →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → F.Size lam bv b → 1 ≤ Tz k r F.z → ∀ (q : ℕ) μ B, F.Iso (R μ) B →
      ∀ w ∈ (R μ).iso P (lowK (sgnCN k r) μ),
        (InPP lam (q₀ - ((r + 1) * q : ℕ)) μ → HypJ k r bv (2 * ((r + 1) * q)) →
          MomAll (R μ) F B (H1 k r (Tz k r F.z) κ b 4 bv) q w) ∧
        ∀ (l : ℕ) (hl : l ≤ r + 1), InPP lam (q₀ - ((r + 1) * l * q : ℕ)) μ → HypJ k r bv (2 * ((r + 1) * l * q)) →
          MomProd (R μ) F B (H1 k r (Tz k r F.z) κ b 4 bv) hl q w
def KeyBound : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q : ℝ) R, Setup k r c Ch P lam bv h q R →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → ∀ (dual : Bool) (l : ℕ) (hl : l ≤ r + 1) μ, InPP lam q μ →
      (∀ I : Idx k r l, InPP lam q (μ + wtI dual I)) → ∀ ι p ep, IsTensDec R dual P l μ ι p →
      IsHHNorm R dual l μ ι ep → ∀ B, F.Iso (R μ) B → ∀ I (BI : (R (μ + wtI dual I)).H → F.W) (β : ℂ), F.Iso _ BI →
        (∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ, omB dual P F.z hl B (ι I y) = β • BI y) →
        ∀ x, IsKFinHpk (k := k) (r := r) (R (μ + wtI dual I)).σ x →
          ‖β‖ₑ ^ 2 * ‖x‖ₑ ^ 2 ≤ (R (μ + wtI dual I)).mass F.ν BI
            (fun g => (∏ a : Fin l, lA k r F.z g (Fin.castLE hl a)) ^ 2) x
def ScalarBound : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch C₀ : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q b : ℝ) R,
    Setup k r c Ch P lam bv h q R → C₀ * ((2 * r + k + 1 : ℕ) : ℝ) ^ 7 ≤ bv →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → F.Size lam bv b → 1 ≤ Tz k r F.z →
    ∀ (dual : Bool) (l : ℕ) (hl : l ≤ r + 1) μ, InPP lam (q - ((r + 1) * (r + 2) : ℕ)) μ →
      ∀ ι p ep, IsTensDec R dual P l μ ι p → IsHHNorm R dual l μ ι ep → ∀ B, F.Iso (R μ) B →
      ∀ I (BI : (R (μ + wtI dual I)).H → F.W) (β : ℂ), F.Iso _ BI →
        (∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ, omB dual P F.z hl B (ι I y) = β • BI y) →
        ‖β‖ ≤ H1 k r (Tz k r F.z) κ b 4 bv ^ l
def CoefProduct : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (R : (Fin (2 * r + k + 1) → ℝ) → HRep k r) (dual : Bool) (l : ℕ) μ ι p ep,
    IsCayleyU k r (sgnCN k r) P → IsTensDec R dual P l μ ι p → IsHHNorm R dual l μ ι ep →
    ∀ x y : Idx k r l → (R μ).H, (R μ).SmT x → (R μ).SmT y → ∀ g ∈ UH (Hpk k r),
      (∀ v ∈ smoothVecs (k := k) (r := r) (R μ).σ, (R μ).σ g v ∈ smoothVecs (k := k) (r := r) (R μ).σ) →
      (∀ I : Idx k r l, ∀ v ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ,
        (R (μ + wtI dual I)).σ g v ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ) →
      (R μ).hh ((R μ).tens dual P g x) y = ∑ I, (ep I : ℂ) * ⟪p I y, (R (μ + wtI dual I)).σ g (p I x)⟫_ℂ
def HRep.Dg (A : HRep k r) (P : Mat k r) (x : Idx k r 1 → A.H) : Idx k r 1 → A.H :=
  fun b => -A.E P (el b) (el b) (x b)
def HRep.Off (A : HRep k r) (P : Mat k r) (x : Idx k r 1 → A.H) : Idx k r 1 → A.H :=
  fun b => -∑ c ∈ univ.erase b, A.E P (el b) (el c) (x c)
def HRep.KfT (A : HRep k r) {l : ℕ} (x : Idx k r l → A.H) : Prop := ∀ I, IsKFinHpk (k := k) (r := r) A.σ (x I)
def HRep.casK (A : HRep k r) (P : Mat k r) (v : A.H) : A.H :=
  ∑ a, ∑ b, if sgnCN k r a = sgnCN k r b then A.E P a b (A.E P b a v) else 0
def HRep.casG (A : HRep k r) (P : Mat k r) (v : A.H) : A.H := ∑ a, ∑ b, A.E P a b (A.E P b a v)
def omVec (dual : Bool) (P : Mat k r) (z : Fin (2 * r + k + 1) → ℂ) {l : ℕ} (hl : l ≤ r + 1) (I : Idx k r l) : ℂ :=
  if dual then (epsI I : ℂ) * star (omCoord P z hl I) else omCoord P z hl I
def omTens {H : Type} [SMul ℂ H] (dual : Bool) (P : Mat k r) (z : Fin (2 * r + k + 1) → ℂ) {l : ℕ} (hl : l ≤ r + 1)
    (v : H) : Idx k r l → H :=
  fun I => omVec dual P z hl I • v
def Dsgn (dual : Bool) (z z' : Fin (2 * r + k + 1) → ℂ) {l : ℕ} (hl : l ≤ r + 1) (g : Mat k r) : ℂ :=
  if dual then star (Dmin k r z z' g ⟨l, by omega⟩) else Dmin k r z z' g ⟨l, by omega⟩
def Flag.perInt (F : Flag k r) (A : HRep k r) (w v : A.H) (s : Mt k r) : F.W →L[ℂ] F.W :=
  ⟪v, A.σ (Matrix.of s) w⟫_ℂ • GlobalTheory.SgInf.PiS (psi k r F.z F.cψ) F.π (Matrix.of s)⁻¹
def Flag.IsPeriodMap (F : Flag k r) (A : HRep k r) (l : A.H → F.W) : Prop :=
  IsBesselMapSm F.z (psi k r F.z F.cψ) A.σ F.π l ∧
    ∀ w ∈ smoothVecs (k := k) (r := r) A.σ, ∀ v, IsKFinHpk (k := k) (r := r) A.σ v →
      Integrable (F.perInt A w v) F.μS ∧ ∫ s, F.perInt A w v s ∂F.μS = GlobalTheory.SgInf.rk1 (l w) (l v)
def PeriodIso : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q : ℝ) R, Setup k r c Ch P lam bv h q R →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → ∀ μ, InPP lam q μ →
      (∃ l, F.IsPeriodMap (R μ) l) ∧
      ∀ l, F.IsPeriodMap (R μ) l → (∃ v ∈ smoothVecs (k := k) (r := r) (R μ).σ, l v ≠ 0) → ∀ w₀ : (R μ).H, w₀ ≠ 0 →
        F.Iso (R μ) (fun v => (Real.sqrt (fdegH F.μG (R μ).σ w₀) : ℂ) • l v)
def PeriodNonzero : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q : ℝ) R, Setup k r c Ch P lam bv h q R →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → ∀ μ, InPP lam q μ →
      ∀ B₀, IsBesselMapSm F.z (psi k r F.z F.cψ) (R μ).σ F.π B₀ →
        (∃ v ∈ smoothVecs (k := k) (r := r) (R μ).σ, B₀ v ≠ 0) →
        ∀ l, F.IsPeriodMap (R μ) l → ∃ v ∈ smoothVecs (k := k) (r := r) (R μ).σ, l v ≠ 0
def IsoExists : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q : ℝ) R, Setup k r c Ch P lam bv h q R →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → ∀ μ, InPP lam q μ →
      ∀ B₀, IsBesselMapSm F.z (psi k r F.z F.cψ) (R μ).σ F.π B₀ →
        (∃ v ∈ smoothVecs (k := k) (r := r) (R μ).σ, B₀ v ≠ 0) →
        ∃ a : ℂ, a ≠ 0 ∧ F.Iso (R μ) (fun v => a • B₀ v)
def CasimirSums : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ, IsCayleyU k r (sgnCN k r) P → IsHCParam μ → A.IsDSAt P μ →
    ∀ w, IsKFinHpk (k := k) (r := r) A.σ w →
      ((∑ a, ∑ b, if a ≠ b ∧ sgnCN k r a = sgnCN k r b then ‖A.E P a b w‖ ^ 2 else 0 : ℝ) : ℂ) =
        ⟪w, A.casK P w - ∑ a, A.E P a a (A.E P a a w)⟫_ℂ ∧
      ((∑ a, ∑ b, if sgnCN k r a ≠ sgnCN k r b then ‖A.E P a b w‖ ^ 2 else 0 : ℝ) : ℂ) =
        ⟪w, A.casK P w - A.casG P w⟫_ℂ
def VVStable : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ μ, InPP lam (q - 1) μ → ∀ ι p, IsTensDec R true P 1 μ ι p → ∀ j : ℕ,
      (∃ S : Submodule ℂ (Idx k r 1 → (R μ).H), (S : Set _) = VV R P μ p j ∧ FiniteDimensional ℂ S) ∧
      (∀ x ∈ VV R P μ p j, (R μ).KfT x ∧ (R μ).EE P x ∈ VV R P μ p j ∧ ∀ s, ι s (p s x) ∈ VV R P μ p j) ∧
      ∀ φ : (Idx k r 1 → (R μ).H) → Idx k r 1 → (R μ).H, (∀ x, (R μ).KfT x → (R μ).KfT (φ x)) →
        (∀ (a : ℂ) x y, (R μ).KfT x → (R μ).KfT y → φ (a • x + y) = a • φ x + φ y) →
        (∀ t ∈ UH (Hpk k r), t ∈ Matrix.unitaryGroup (Fin (2 * r + k + 1)) ℂ → ∀ x, (R μ).KfT x →
          φ ((R μ).tens true P t x) = (R μ).tens true P t (φ x)) →
        ∀ x ∈ VV R P μ p j, φ x ∈ VV R P μ p j
def DiagOff : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ (bs : ℝ), IsCayleyU k r (sgnCN k r) P → IsHCParam μ → A.IsDSAt P μ →
    (∀ a, |μ a| + ((2 * r + k + 1 : ℕ) : ℝ) ≤ bs) → ∀ j : ℕ,
      (∀ ν ω, ∀ w ∈ A.iso P ν, IsWtOn (Formalism.REAL.Kset (sgnCN k r)) (A.onJ P) ω w → ∀ c : Idx k r 1,
        A.Dg P (Pi.single c w) = ((-ω (el c) : ℝ) : ℂ) • (Pi.single c w : Idx k r 1 → A.H)) ∧
      (∀ ω, dist1 ω (lowK (sgnCN k r) μ) ≤ j + 2 → ∀ c,
        |-ω c - (-μ c + (1 - ((2 * r + k + 1 : ℕ) : ℝ)) / 2)| ≤ j + ((2 * r + k + 1 : ℕ) : ℝ) + 1) ∧
      ∀ x : Idx k r 1 → A.H, (∀ a, x a ∈ A.filt P μ (j + 2)) →
        nrm2 (A.Off P x) ≤ (((2 * r + k + 1 : ℕ) : ℝ) - 1) *
          (8 * (bs + (j + 2)) * (((2 * r + k + 1 : ℕ) : ℝ) ^ 2 + (j + 2))) * nrm2 x
def OpNorms : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ μ, InPP lam (q - 1) μ → ∀ ι p, IsTensDec R true P 1 μ ι p → ∀ j, HypJ k r bv j → ∀ x ∈ VV R P μ p j,
      nrm2 ((R μ).Off P x) ≤ (bv / 16) ^ 2 * nrm2 x ∧ nrm2 ((R μ).EE P x) ≤ (3 * bv) ^ 2 * nrm2 x ∧
      nrm2 (∑ s ∈ univ.filter (fun s : Idx k r 1 => k - 1 ≤ (el s).val), ι s (p s x)) ≤ (31 / 13) ^ 2 * nrm2 x
def SummandOrth : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ (dual : Bool) (l : ℕ), l ≤ r + 1 → ∀ μ, InPP lam q μ → (∀ I : Idx k r l, InPP lam q (μ + wtI dual I)) →
      ∀ ι p, IsTensDec R dual P l μ ι p →
        (∀ I, ∃ t : ℝ, t ≠ 0 ∧ ∀ x ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ,
          ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ,
            (R μ).hh (ι I x) (ι I y) = (t : ℂ) * ⟪y, x⟫_ℂ) ∧
        ∀ I J, I ≠ J → ∀ x ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual I)).σ,
          ∀ y ∈ smoothVecs (k := k) (r := r) (R (μ + wtI dual J)).σ, (R μ).hh (ι I x) (ι J y) = 0
def LastLength : Prop :=
  ∀ (k r : ℕ) (z : Fin (2 * r + k + 1) → ℂ) (g : Mat k r), inWb k r z → 0 < Tz k r z → g ∈ UH (Hpk k r) →
    Tz k r z ≤ lA k r z g (Fin.last r) ^ 2
def MomentLowA : Prop :=
  ∀ c : ℝ, 0 < c → ∃ Ch : ℝ, 0 < Ch ∧ ∀ (k r : ℕ) (P : Mat k r) lam (bv h q₀ b : ℝ) R, Setup k r c Ch P lam bv h q₀ R →
    ∀ (F : Flag k r) (κ : ℝ), F.Ok κ → F.Size lam bv b → ∀ (q : ℕ) μ, InPP lam (q₀ - q) μ → HypJ k r bv (2 * q) →
      ∀ B, F.Iso (R μ) B → ∀ w ∈ (R μ).iso P (lowK (sgnCN k r) μ),
        (R μ).mass F.ν B (fun g => lA k r F.z g 0 ^ (2 * q)) w ≤
          ENNReal.ofReal (H0 k r (Tz k r F.z) κ b 4 bv ^ (2 * q)) * ‖w‖ₑ ^ 2
def MomentLowB : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) μ (bs : ℝ) (F : Flag k r) (κ : ℝ), IsCayleyU k r (sgnCN k r) P →
    IsHCParam μ → A.IsDSAt P μ → (∀ a, |μ a| + ((2 * r + k + 1 : ℕ) : ℝ) ≤ bs) → F.Ok κ → ∀ B, F.Iso A B →
      ∀ (q : ℕ) (a : Fin r), ∀ w ∈ A.iso P (lowK (sgnCN k r) μ),
        A.mass F.ν B (fun g => (lA k r F.z g a.succ / lA k r F.z g a.castSucc) ^ (2 * q)) w ≤
          ENNReal.ofReal ((3 * ((2 * r + k + 1 : ℕ) : ℝ) * (bs + 2 * q) / κ) ^ (2 * q)) * ‖w‖ₑ ^ 2
def MinorCoef : Prop :=
  ∀ (k r : ℕ) (P : Mat k r) (A : HRep k r) (dual : Bool) (l : ℕ) (hl : l ≤ r + 1) (z z' : Fin (2 * r + k + 1) → ℂ),
    IsCayleyU k r (sgnCN k r) P → ∀ g ∈ UH (Hpk k r), ∀ v v' : A.H,
      Dsgn dual z z' hl g * ⟪v, A.σ g v'⟫_ℂ = A.hh (A.tens dual P g (omTens dual P z' hl v')) (omTens dual P z hl v)
def KFinProj : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ (dual : Bool) (l : ℕ) (hl : l ≤ r + 1) μ, InPP lam q μ → (∀ I : Idx k r l, InPP lam q (μ + wtI dual I)) →
      ∀ ι p, IsTensDec R dual P l μ ι p → ∀ I,
        (∀ y, IsKFinHpk (k := k) (r := r) (R (μ + wtI dual I)).σ y → (R μ).KfT (ι I y)) ∧
        (∀ x, (R μ).KfT x → IsKFinHpk (k := k) (r := r) (R (μ + wtI dual I)).σ (p I x)) ∧
        ∀ z v, IsKFinHpk (k := k) (r := r) (R μ).σ v →
          IsKFinHpk (k := k) (r := r) (R (μ + wtI dual I)).σ (p I (omTens dual P z hl v))
def MinorProduct : Prop :=
  ∀ (k r : ℕ) (c Ch : ℝ) (P : Mat k r) lam (bv h q : ℝ) R, 0 < c → 0 < Ch → Setup k r c Ch P lam bv h q R →
    ∀ (dual : Bool) (l : ℕ) (hl : l ≤ r + 1) μ, InPP lam q μ → (∀ I : Idx k r l, InPP lam q (μ + wtI dual I)) →
      ∀ ι p ep, IsTensDec R dual P l μ ι p → IsHHNorm R dual l μ ι ep → ∀ (z z' : Fin (2 * r + k + 1) → ℂ) v v',
        IsKFinHpk (k := k) (r := r) (R μ).σ v → IsKFinHpk (k := k) (r := r) (R μ).σ v' → ∀ g ∈ UH (Hpk k r),
          Dsgn dual z z' hl g * ⟪v, (R μ).σ g v'⟫_ℂ =
            ∑ I, (ep I : ℂ) * ⟪p I (omTens dual P z hl v), (R (μ + wtI dual I)).σ g (p I (omTens dual P z' hl v'))⟫_ℂ
example (dual : Bool) (z z' : Fin (2 * r + k + 1) → ℂ) (g : Mat k r) : Dsgn dual z z' (Nat.zero_le _) g = 1 := by
  cases dual <;> simp [Dsgn, Dmin]
example : Dsgn (k := 1) (r := 0) false (Inh.z0 1) (Inh.z0 1) (l := 1) le_rfl 1 = -1 := by
  simp [Dsgn, Dmin, Zhat, fvec, herm, Inh.z0, bvec, wI, Hpk, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    Pi.single_apply]
end GlobalTheory.Mom


