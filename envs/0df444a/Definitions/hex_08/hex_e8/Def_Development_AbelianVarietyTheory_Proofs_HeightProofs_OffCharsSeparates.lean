-- Prove2me | Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
-- name    : Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T17:00:43.779154+00:00
-- url     : https://prove2.me/theorems/08e8da3e-2075-5903-9323-e4800aa39937
-- title:
--   Off Chars Separates
-- statement:
--   Definitions and structural lemmas for Off Chars Separates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OffCharsSeparates.lean

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c5.hex_de.Thm_Formalism_L2_Theta_resEta_inv
import Theorems.hex_1b.hex_1c.Thm_Formalism_L2_Theta_resEta_mul
import Theorems.hex_68.hex_09.Thm_Formalism_L2_Theta_resEta_parity
import Theorems.hex_f5.hex_85.Thm_Formalism_L2_Theta_splitFac_swap
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_4a.hex_7c.Thm_GlobalTheory_Member_isDetRoot_laws
import Theorems.hex_9f.hex_3a.Thm_GlobalTheory_RecDict_exists_isDetRoot
import Theorems.hex_19.hex_a5.Thm_GlobalTheory_WeilTieCompare_actsBy_iff
import Theorems.hex_c3.hex_9e.Thm_GlobalTheory_WeilTieCompare_ev_zero
import Theorems.hex_b0.hex_80.Thm_GlobalTheory_WeilTieCompare_impl_iff
import Theorems.hex_c6.hex_e8.Thm_GlobalTheory_WeilTieCompare_isChange_kap
import Theorems.hex_3f.hex_e8.Thm_GlobalTheory_WeilTieCompare_isChange_kapT
import Theorems.hex_ce.hex_a3.Thm_GlobalTheory_WeilTieCompare_isDetAt_iff
import Theorems.hex_9c.hex_77.Thm_GlobalTheory_WeilTieCompare_isDetRoot_iff
import Theorems.hex_06.hex_22.Thm_GlobalTheory_WeilTieCompare_isSplitIdem_iff
import Theorems.hex_0d.hex_da.Thm_GlobalTheory_WeilTieCompare_splitMod_pos
import Theorems.hex_e0.hex_e4.Thm_GlobalTheory_WeilTieCompare_stdChar_iff
import Theorems.hex_9c.hex_9c.Thm_GlobalTheory_WeilTieCompare_suppAt_iff
import Theorems.hex_cb.hex_bb.Thm_GlobalTheory_WeilTieCompare_theta_iff
import Theorems.hex_55.hex_cf.Thm_GlobalTheory_WeilTieCompare_unit_iff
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
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
namespace GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}
theorem split_iff (V W : HSp D) (χ χ' : X.Chr) : SplittingKernelQuotients.IsSplitting V W (T.eChr χ) (T.eChr χ') ↔
    ResEta D (T.eChr χ) V.rank ∧ ResEta D (T.eChr χ') W.rank := by
  have k : ∀ χ, IsHeckeChar D (T.eChr χ) := fun χ =>
    ((Set.ext_iff.1 T.eChr_range _).1 ⟨χ, rfl⟩).1
  exact ⟨fun h => ⟨h.resA, h.resB⟩, fun h => ⟨k χ, k χ', h.1, h.2⟩⟩
def Rel (C : SplittingKernelQuotients.Core T) (ev : ∀ V W, X.Sch V W →ₗ[ℂ] (WA V W → ℂ))
    (om : ∀ V W, X.Chr → X.Chr → (GA D V × GA D W →* Module.End ℂ (X.Sch V W))) : Prop :=
  ∀ (A B : HSp D) (hr : A.rank < B.rank),
    (∀ Φ, ev A B Φ ∘ kap A B = C.eUp A B hr.le Φ) ∧ (∀ Φ, ev B A Φ ∘ kapT A B = C.eDn A B hr Φ) ∧
    ∀ χA χB hs g h, om A B χA χB (g, h) = C.omUp A B hr.le χA χB hs (g, h) ∧
      om B A χB χA (h, g) = C.omDn A B hr χA χB hs (g, h)
def Match (Wl : WeilTied D X T) (C : SplittingKernelQuotients.Core T) : Prop := Wl.ψ = C.ψ ∧ Rel C Wl.evS Wl.om
def Twist (C : SplittingKernelQuotients.Core T) : Prop :=
  ∀ (A B : HSp D) (hr : A.rank < B.rank) χA χB χA' χB' hs hs' (g : GA D A) (h : GA D B), ∃ cg ch : Circle,
    HeisenbergWeilMatrices.IsTildeVal D (T.eChr χB' / T.eChr χB) (HeisenbergWeilMatrices.detA A g) cg ∧
    HeisenbergWeilMatrices.IsTildeVal D (T.eChr χA' / T.eChr χA) (HeisenbergWeilMatrices.detA B h) ch ∧
    C.om A B hr.le χA' χB' hs' (g, h) = ((cg⁻¹ * ch : Circle) : ℂ) • C.om A B hr.le χA χB hs (g, h)
def ExactModulus (Wl : WeilTied D X T) : Prop :=
  ∀ (A B : HSp D) χ χ', A.rank < B.rank → ResEta D (T.eChr χ) A.rank → ResEta D (T.eChr χ') B.rank →
    ∀ v e, HeisenbergWeilMatrices.IsSplitIdem D v e → ∀ g h, SuppAt e A g → SuppAt e B h → ∀ x y, IsDetAt e A g x → IsDetAt e B h y →
    ∀ ℓ : X.Sch A B →ₗ[ℂ] ℂ,
      (∀ u : WA A B, (∀ i j, cA D e * u i j = u i j) → ∀ Φ Φ',
        Wl.evS A B Φ' = Heisenberg₂ Wl.ψ A B u (Wl.evS A B Φ) → ℓ Φ' = ℓ Φ) →
      ∀ Φ, ℓ (Wl.om A B χ χ' (g, h) Φ) =
        (HeisenbergWeilMatrices.splitMod A B v e (g, h) : ℂ) * (splitFac A B (T.eChr χ) (T.eChr χ') x y : ℂ) * ℓ Φ
def Converges (Wl : WeilTied D X T) : Prop :=
  ∀ (V W : HSp D) χ χ', V.rank ≠ W.rank → ResEta D (T.eChr χ) V.rank → ResEta D (T.eChr χ') W.rank → V.SigOK →
    AllSome (fun m : Measure (GA D V) × Set (GA D V) => IsVolPair D V m.1 m.2) fun m =>
      ∀ (Φ : X.Sch V W) (F : X.cusp V) (h : GA D W),
        IntegrableOn (fun g => Wl.evS V W (Wl.om V W χ χ' (g, h) Φ) 0 * T.ev V (F : X.AF V) g) m.2 m.1
def EqualRank (T : ThetaTied D X) (ψ : AddChar (AF D.host.F) ℂ) : Prop :=
  ∀ A B : HSp D, A.rank = B.rank → ∃ E : X.Sch A B ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta ψ A B,
    ∀ χA χB, SplittingKernelQuotients.IsSplitting A B (T.eChr χA) (T.eChr χB) → ∃ om : SplittingKernelQuotients.Rep ψ A B,
      HeisenbergWeilMatrices.IsWeil ψ (T.eChr χA) (T.eChr χB) om ∧ (A.SigOK → ∀ (Φ : X.Sch A B) (φ : X.cusp A) (h : GA D B),
        SplittingKernelQuotients.IsQuotInt A (T.petC A) (fun g => SplittingKernelQuotients.kern om (E Φ) g h * T.ev A (φ : X.AF A) g)
          (T.ev B (X.th A B χA χB Φ φ) h))
def EqualRankWith (T : ThetaTied D X) (ψ : AddChar (AF D.host.F) ℂ)
    (P : ∀ A B : HSp D, (X.Sch A B → WA A B → ℂ) → Prop) : Prop :=
  ∀ A B : HSp D, A.rank = B.rank → ∃ E : X.Sch A B ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta ψ A B, (P A B fun Φ => (E Φ : WA A B → ℂ)) ∧
    ∀ χA χB, SplittingKernelQuotients.IsSplitting A B (T.eChr χA) (T.eChr χB) → ∃ om : SplittingKernelQuotients.Rep ψ A B,
      HeisenbergWeilMatrices.IsWeil ψ (T.eChr χA) (T.eChr χB) om ∧ (A.SigOK → ∀ (Φ : X.Sch A B) (φ : X.cusp A) (h : GA D B),
        SplittingKernelQuotients.IsQuotInt A (T.petC A) (fun g => SplittingKernelQuotients.kern om (E Φ) g h * T.ev A (φ : X.AF A) g)
          (T.ev B (X.th A B χA χB Φ φ) h))
def EqualRankPure (T : ThetaTied D X) (ψ : AddChar (AF D.host.F) ℂ) : Prop :=
  EqualRankWith T ψ fun A B ev => ∀ Φ, Φ ∈ X.fact A B ↔ SplittingKernelQuotients.IsPure ψ (ev Φ)
def FactPure (Wl : WeilTied D X T) : Prop :=
  ∀ A B : HSp D, A.rank < B.rank →
    (∀ Φ, Φ ∈ X.fact A B ↔ SplittingKernelQuotients.IsPure Wl.ψ (Wl.evS A B Φ ∘ kap A B)) ∧
    ∀ Φ, Φ ∈ X.fact B A ↔ SplittingKernelQuotients.IsPure Wl.ψ (Wl.evS B A Φ ∘ kapT A B)
section FromRel
variable {C : SplittingKernelQuotients.Core T} {ev : ∀ V W, X.Sch V W →ₗ[ℂ] (WA V W → ℂ)}
  {om : ∀ V W, X.Chr → X.Chr → (GA D V × GA D W →* Module.End ℂ (X.Sch V W))}
theorem Rel.up (R : Rel C ev om) {A B : HSp D} (hr : A.rank < B.rank) {χA χB} (hs) (g h) (Φ) :
    C.eUp A B hr.le (om A B χA χB (g, h) Φ) = C.om A B hr.le χA χB hs (g, h) (C.eUp A B hr.le Φ) := by
  rw [((R A B hr).2.2 χA χB hs g h).1]
  simp [SplittingKernelQuotients.Core.omUp, LinearEquiv.conj_apply]
theorem Rel.dn (R : Rel C ev om) {A B : HSp D} (hr : A.rank < B.rank) {χA χB} (hs) (g h) (Φ) :
    C.eDn A B hr (om B A χB χA (h, g) Φ) = C.om A B hr.le χA χB hs (g, h) (C.eDn A B hr Φ) := by
  rw [((R A B hr).2.2 χA χB hs g h).2]
  simp [SplittingKernelQuotients.Core.omDn, LinearEquiv.conj_apply]
theorem Rel.kernUp (R : Rel C ev om) {A B : HSp D} (hr : A.rank < B.rank) {χA χB} (hs) (g h) (Φ) :
    ev A B (om A B χA χB (g, h) Φ) 0 = SplittingKernelQuotients.kern (C.om A B hr.le χA χB hs) (C.eUp A B hr.le Φ) g h := by
  rw [ev_zero (R A B hr).1, R.up hr hs]; rfl
theorem Rel.kernDn (R : Rel C ev om) {A B : HSp D} (hr : A.rank < B.rank) {χA χB} (hs) (g h) (Φ) :
    ev B A (om B A χB χA (h, g) Φ) 0 = SplittingKernelQuotients.kern (C.om A B hr.le χA χB hs) (C.eDn A B hr Φ) g h := by
  rw [ev_zero (R A B hr).2.1, R.dn hr hs]; rfl
theorem Rel.transpose_iff (R : Rel C ev om) {A B : HSp D} (hr : A.rank < B.rank) (Φ : X.Sch A B) (Φ' : X.Sch B A) :
    (∀ x : WA A B, ev B A Φ' xᵀ = ev A B Φ x) ↔ C.eDn A B hr Φ' = C.eUp A B hr.le Φ := by
  rw [(kap A B).surjective.forall, Subtype.ext_iff, ← (R A B hr).1, ← (R A B hr).2.1, funext_iff]
  rfl
theorem Rel.transpose_iff' (R : Rel C ev om) {A B : HSp D} (hr : A.rank < B.rank) (Φ : X.Sch A B) (Φ' : X.Sch B A) :
    (∀ x : WA B A, ev A B Φ xᵀ = ev B A Φ' x) ↔ C.eDn A B hr Φ' = C.eUp A B hr.le Φ := by
  rw [← R.transpose_iff hr]
  exact ⟨fun h x => (h xᵀ).symm, fun h x => (h xᵀ).symm⟩
theorem Rel.smul (R : Rel C ev om) {A B : HSp D} (hr : A.rank < B.rank) {χA χB χA' χB' hs hs' g h} {c : ℂ}
    (H : C.om A B hr.le χA' χB' hs' (g, h) = c • C.om A B hr.le χA χB hs (g, h)) :
    om A B χA' χB' (g, h) = c • om A B χA χB (g, h) ∧ om B A χB' χA' (h, g) = c • om B A χB χA (h, g) := by
  constructor
  · refine LinearMap.ext fun Φ => (C.eUp A B hr.le).injective ?_
    rw [R.up hr hs', H, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, R.up hr hs]
  · refine LinearMap.ext fun Φ => (C.eDn A B hr).injective ?_
    rw [R.dn hr hs', H, LinearMap.smul_apply, LinearMap.smul_apply, map_smul, R.dn hr hs]
theorem tilde_val {χ : (AE D)ˣ →* Circle} (h0 : ResEta D χ 0) (V : HSp D) (g : GA D V) {x : (AE D)ˣ}
    (hx : IsDetRoot V g x) : HeisenbergWeilMatrices.IsTildeVal D χ (HeisenbergWeilMatrices.detA V g) (χ x) := by
  refine ⟨⟨x, (isDetRoot_iff V g x).1 hx⟩, fun y hy => ?_⟩
  obtain ⟨a, rfl⟩ := (GlobalTheory.Member.isDetRoot_laws D V).2.1 g x y hx ((isDetRoot_iff V g y).2 hy)
  obtain ⟨η, hη⟩ := h0.1
  rw [map_mul, h0.2 η hη, pow_zero, mul_one]
theorem tilde_one {χ : (AE D)ˣ →* Circle} {u c} (h : HeisenbergWeilMatrices.IsTildeVal D (χ / χ) u c) : c = 1 := by
  obtain ⟨x, hx⟩ := h.1
  rw [← h.2 x hx, div_self', MonoidHom.one_apply]
theorem tilde_mul {χ ν : X.Chr} {V : HSp D} {g : GA D V} {x c} (hx : IsDetRoot V g x)
    (h : HeisenbergWeilMatrices.IsTildeVal D (T.eChr (χ * ν) / T.eChr χ) (HeisenbergWeilMatrices.detA V g) c) : c = T.eChr ν x := by
  rw [map_mul, mul_div_cancel_left] at h
  exact (h.2 x ((isDetRoot_iff V g x).1 hx)).symm
theorem Twist.target (H : Twist C) (A B : HSp D) (hr : A.rank < B.rank) (χA χB ν hs hs' g h x) (hx : IsDetRoot A g x) :
    C.om A B hr.le χA (χB * ν) hs' (g, h) = (((T.eChr ν x)⁻¹ : Circle) : ℂ) • C.om A B hr.le χA χB hs (g, h) := by
  obtain ⟨cg, ch, h1, h2, h3⟩ := H A B hr χA χB χA (χB * ν) hs hs' g h
  rwa [tilde_one h2, tilde_mul hx h1, mul_one] at h3
theorem Twist.source (H : Twist C) (A B : HSp D) (hr : A.rank < B.rank) (χA χB ν hs hs' g h x) (hx : IsDetRoot B h x) :
    C.om A B hr.le (χA * ν) χB hs' (g, h) = ((T.eChr ν x : Circle) : ℂ) • C.om A B hr.le χA χB hs (g, h) := by
  obtain ⟨cg, ch, h1, h2, h3⟩ := H A B hr χA χB (χA * ν) χB hs hs' g h
  rwa [tilde_one h1, tilde_mul hx h2, inv_one, one_mul] at h3
theorem Rel.twist (R : Rel C ev om) : TwRule T om → Twist C := by
  intro H A B hr χA χB χA' χB' hs hs' g h
  obtain ⟨x, hx⟩ := GlobalTheory.RecDict.exists_isDetRoot D A g
  obtain ⟨y, hy⟩ := GlobalTheory.RecDict.exists_isDetRoot D B h
  have z : ∀ {χ χ' : X.Chr} {n}, ResEta D (T.eChr χ) n → ResEta D (T.eChr χ') n → ResEta D (T.eChr (χ' / χ)) 0 :=
    fun {χ χ' n} h h' => by
      rw [div_eq_mul_inv, map_mul, map_inv]
      exact resEta_parity (resEta_mul h' (resEta_inv h)) (by omega)
  have hA := z hs.resA hs'.resA
  have hB := z hs.resB hs'.resB
  have e1 := H.twW_up A B χA' χB (χB' / χB) hr hs'.resA hs.resB hB g h x hx
  have e2 := H.twV_up A B χA χB (χA' / χA) hr hs.resA hs.resB hA g h y hy
  rw [mul_div_cancel] at e1 e2
  refine ⟨_, _, map_div T.eChr _ _ ▸ tilde_val hB A g hx, map_div T.eChr _ _ ▸ tilde_val hA B h hy, ?_⟩
  refine LinearMap.ext fun f => ?_
  obtain ⟨Φ, rfl⟩ := (C.eUp A B hr.le).surjective f
  rw [LinearMap.smul_apply, ← R.up hr hs, ← R.up hr hs', e1, e2, smul_smul, LinearMap.smul_apply, map_smul,
    Circle.coe_mul, map_div, map_div]
theorem Rel.twRule (R : Rel C ev om) (H : Twist C) : TwRule T om := by
  have m : ∀ {χ ν : X.Chr} {n}, ResEta D (T.eChr χ) n → ResEta D (T.eChr ν) 0 → ResEta D (T.eChr (χ * ν)) n :=
    fun h h' => by rw [map_mul]; exact resEta_mul h h'
  exact ⟨fun V W χ χ' ν hr h1 h2 h0 g h x hx => (R.smul hr (H.target V W hr χ χ' ν ((split_iff _ _ _ _).2 ⟨h1, h2⟩)
      ((split_iff _ _ _ _).2 ⟨h1, m h2 h0⟩) g h x hx)).1,
    fun V W χ χ' ν hr h1 h2 h0 g h x hx => (R.smul hr (H.source V W hr χ χ' ν ((split_iff _ _ _ _).2 ⟨h1, h2⟩)
      ((split_iff _ _ _ _).2 ⟨m h1 h0, h2⟩) g h x hx)).1,
    fun V W χ χ' ν hr h1 h2 h0 g h x hx => (R.smul hr (H.source W V hr χ' χ ν ((split_iff _ _ _ _).2 ⟨h2, h1⟩)
      ((split_iff _ _ _ _).2 ⟨m h2 h0, h1⟩) h g x hx)).2,
    fun V W χ χ' ν hr h1 h2 h0 g h x hx => (R.smul hr (H.target W V hr χ' χ ν ((split_iff _ _ _ _).2 ⟨h2, h1⟩)
      ((split_iff _ _ _ _).2 ⟨h2, m h1 h0⟩) h g x hx)).2⟩
theorem Rel.twRule_iff (R : Rel C ev om) : TwRule T om ↔ Twist C := ⟨R.twist, R.twRule⟩
end FromRel
theorem range_eq {A B V W : HSp D} {κ : WA A B ≃+ WA V W} {σ} (hκ : IsChange κ σ) {ψ : AddChar (AF D.host.F) ℂ}
    (hψ : Continuous ψ) {S : Type} [AddCommGroup S] [Module ℂ S] {ev : S →ₗ[ℂ] (WA V W → ℂ)}
    {E : S ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta ψ A B} (hE : ∀ Φ, ev Φ ∘ κ = E Φ) : Set.range ev = {f | IsThetaFun ψ V W f} := by
  ext f
  rw [Set.mem_ofPred_eq, theta_iff hκ hψ]
  constructor
  · rintro ⟨Φ, rfl⟩
    rw [hE]; exact (E Φ).2
  · intro h
    obtain ⟨Φ, hΦ⟩ := E.surjective ⟨_, h⟩
    exact ⟨Φ, κ.surjective.injective_comp_right ((hE Φ).trans (congrArg Subtype.val hΦ))⟩
theorem scalar_eq {A B : HSp D} (hr : A.rank ≤ B.rank) (c c' : (AE D)ˣ →* Circle) {v e} (he : HeisenbergWeilMatrices.IsSplitIdem D v e)
    (g : GA D A) (h : GA D B) : HeisenbergWeilMatrices.splitScalar A B c c' he (g, h) = (HeisenbergWeilMatrices.splitMod A B v e (g, h) : ℂ) *
      (splitFac A B c c' (HeisenbergWeilMatrices.atIdem he.idem (HeisenbergWeilMatrices.detA A g)) (HeisenbergWeilMatrices.atIdem he.idem (HeisenbergWeilMatrices.detA B h)) : ℂ) := by
  unfold splitFac
  rw [if_pos hr, mul_comm]
  rfl
section Build
variable {C : SplittingKernelQuotients.Core T} {ev : ∀ V W, X.Sch V W →ₗ[ℂ] (WA V W → ℂ)}
  {om : ∀ V W, X.Chr → X.Chr → (GA D V × GA D W →* Module.End ℂ (X.Sch V W))}
theorem Rel.splitUp (R : Rel C ev om) {A B : HSp D} (hr : A.rank < B.rank) {χ χ'}
    (hs : SplittingKernelQuotients.IsSplitting A B (T.eChr χ) (T.eChr χ')) {v e} (he : HeisenbergWeilMatrices.IsSplitIdem D v e) {g h}
    (hg : SuppAt e A g) (hh : SuppAt e B h) {x y} (hx : IsDetAt e A g x) (hy : IsDetAt e B h y) :
    HeisenbergWeilMatrices.ActsBy e (C.om A B hr.le χ χ' hs (g, h))
      ((HeisenbergWeilMatrices.splitMod A B v e (g, h) : ℂ) * (splitFac A B (T.eChr χ) (T.eChr χ') x y : ℂ)) := by
  rw [(isDetAt_iff he.idem A g x).1 hx, (isDetAt_iff he.idem B h y).1 hy, ← scalar_eq hr.le]
  exact (C.om_weil A B hr.le χ χ' hs).split v e he (g, h) ((suppAt_iff he A g).1 hg) ((suppAt_iff he B h).1 hh)
def Rel.tied (R : Rel C ev om) (hi : ∀ V W, Function.Injective (ev V W)) (tw : Twist C) : WeilTied D X T where
  ψ := C.ψ
  ψ_std := (stdChar_iff _).2 C.ψ_std
  evS := ev
  evS_inj := hi
  evS_range V W hne := by
    rcases lt_or_gt_of_ne hne with hr | hr
    · exact range_eq (isChange_kap hr.le) C.ψ_std.1.1 (R V W hr).1
    · exact range_eq (isChange_kapT hr) C.ψ_std.1.1 (R W V hr).2.1
  om := om
  om_heis V W χ χ' hne h1 h2 g h := by
    have hs := (split_iff V W χ χ').2 ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hr | hr
    · exact (impl_iff (isChange_kap hr.le) (R V W hr).1 (R.up hr hs g h) g h).2 ((C.om_weil _ _ _ _ _ hs).impl _)
    · exact (impl_iff (isChange_kapT hr) (R W V hr).2.1 (R.dn hr hs.symm h g) g h).2
        ((C.om_weil _ _ _ _ _ hs.symm).impl _)
  om_aut V W χ χ' hne h1 h2 γ hγ γ' hγ' Φ := by
    have hs := (split_iff V W χ χ').2 ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hr | hr
    · rw [R.kernUp hr hs, ev_zero (R V W hr).1]
      exact (C.om_weil _ _ _ _ _ hs).rat γ hγ γ' hγ' _
    · rw [R.kernDn hr hs.symm, ev_zero (R W V hr).2.1]
      exact (C.om_weil _ _ _ _ _ hs.symm).rat γ' hγ' γ hγ _
  om_cont V W χ χ' hne h1 h2 Φ w := by
    have hs := (split_iff V W χ χ').2 ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hr | hr
    · obtain ⟨x, rfl⟩ := (kap V W).surjective w
      refine ((C.om_weil V W hr.le _ _ hs).cont (C.eUp V W hr.le Φ) x).congr fun p => ?_
      rw [← R.up hr hs p.1 p.2, ← (R V W hr).1]; rfl
    · obtain ⟨x, rfl⟩ := (kapT W V).surjective w
      refine (((C.om_weil W V hr.le _ _ hs.symm).cont (C.eDn W V hr Φ) x).comp continuous_swap).congr fun p => ?_
      have := congrFun ((R W V hr).2.1 (om V W χ χ' (p.1, p.2) Φ)) x
      rw [R.dn hr hs.symm p.2 p.1] at this
      exact this.symm
  om_unit V W χ χ' hne h1 h2 μ 𝓕 hμ hF p Φ := by
    have hs := (split_iff V W χ χ').2 ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hr | hr
    · refine (unit_iff (isChange_kap hr.le) (R V W hr).1 C.ψ_std.1 hr.le Φ (om V W χ χ' (p.1, p.2) Φ)).2 ?_ μ 𝓕 hμ hF
      rw [R.up hr hs]
      exact (C.om_weil _ _ _ _ _ hs).unitary _ _
    · refine (unit_iff (isChange_kapT hr) (R W V hr).2.1 C.ψ_std.1 hr.le Φ (om V W χ χ' (p.1, p.2) Φ)).2 ?_ μ 𝓕 hμ hF
      rw [R.dn hr hs.symm]
      exact (C.om_weil _ _ _ _ _ hs.symm).unitary _ _
  om_split V W χ χ' hne h1 h2 e he g h hg hh x y hx hy := by
    have hs := (split_iff V W χ χ').2 ⟨h1, h2⟩
    obtain ⟨v, he⟩ := (isSplitIdem_iff e).1 he
    rcases lt_or_gt_of_ne hne with hr | hr
    · exact ⟨_, splitMod_pos he V W (g, h), (actsBy_iff (isChange_kap hr.le) (R V W hr).1 (R.up hr hs g h) e _).2
        (R.splitUp hr hs he hg hh hx hy)⟩
    · refine ⟨_, splitMod_pos he W V (h, g), ?_⟩
      rw [← splitFac_swap V W hne]
      exact (actsBy_iff (isChange_kapT hr) (R W V hr).2.1 (R.dn hr hs.symm h g) e _).2
        (R.splitUp hr hs.symm he hh hg hy hx)
  om_tw := R.twRule_iff.2 tw
  om_swap V W χ χ' hne h1 h2 g h Φ Φ' H := by
    have hs := (split_iff V W χ χ').2 ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hr | hr
    · rw [R.transpose_iff hr] at H ⊢
      rw [R.up hr hs, R.dn hr hs, H]
    · rw [R.transpose_iff' hr] at H ⊢
      rw [R.up hr hs.symm, R.dn hr hs.symm, H]
  th V W χ χ' hne h1 h2 hsig μ 𝓕 hv Φ F h := by
    have hs := (split_iff V W χ χ').2 ⟨h1, h2⟩
    rcases lt_or_gt_of_ne hne with hr | hr
    · simp only [R.kernUp hr hs]
      exact ((C.thUp V W hr.le χ χ' hs hsig Φ F h).2 (μ, 𝓕) hv).2
    · simp only [R.kernDn hr hs.symm]
      exact ((C.thDn W V hr χ' χ hs.symm hsig Φ F h).2 (μ, 𝓕) hv).2
end Build
open Classical in

def junkSig (X : ThetaX D) (J : ∀ V W, X.Sch V W →ₗ[ℂ] X.cusp V →ₗ[ℂ] X.AF W) : ThetaX D :=
  { X with th := fun V W χ χ' => if V.SigOK then X.th V W χ χ' else J V W }
structure Beyond (Wl : WeilTied D X T) : Prop where
  modulus : ExactModulus Wl
  converges : Converges Wl
  equalRank : EqualRankPure T Wl.ψ
  fact : FactPure Wl
  offChars : SplittingKernelQuotients.OffChars T
  offSig : SplittingKernelQuotients.OffSig X
end GlobalTheory.WeilTieCompare
end


