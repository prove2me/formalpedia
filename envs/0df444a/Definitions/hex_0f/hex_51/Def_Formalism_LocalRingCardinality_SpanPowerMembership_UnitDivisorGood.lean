-- Prove2me | Definitions.hex_0f.hex_51.Def_Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
-- name    : Formalism_LocalRingCardinality_SpanPowerMembership_UnitDivisorGood
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T17:49:46.39627+00:00
-- url     : https://prove2.me/theorems/0f511e88-eaa2-5190-a6af-c323b7bfb7c2
-- title:
--   Unit Divisor Good
-- statement:
--   Definitions and structural lemmas for Unit Divisor Good, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/UnitDivisorGood.lean

import Definitions.hex_82.hex_5a.Def_Formalism_LocalRingCardinality_SpanPowerMembership_TrivialLocalDataRank
import Definitions.hex_04.hex_0d.Def_Formalism_CyclotomicNorms_StatementT
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
namespace Formalism.BasicNotions.Examples₂.ND
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Examples₂
variable (Tau : Type) [Fintype Tau]
abbrev period2 : PeriodMap R0 (chain1 Tau) where
  Mt := ℂ
  Wz := ℂ
  evz := cst.symm.toLinearMap
  Wrow := ℂ
  lowerMap := LinearMap.id
  period := LinearMap.mul ℂ ℂ
def oneOLat {O : Type} [CommRing O] (φ : O →+* ℂ) : Rows.OLat O φ ℂ :=
  ⟨{1}, by rw [Finset.coe_singleton]; exact span_one_C⟩
section Rows
variable (LL : Type) [Field LL] [NumberField LL] (embLL : LL →+* ℂ) (P : Rows.Places LL)
  (hTau : Fintype.card Tau = R0.f) (Dst : ℝ)
  (sha : ℕ → ℕ → ℚ) (hsha : ∀ l e, 0 ≤ sha l e) (cg : ℕ) (hcg : 0 < cg)
  (eo : ℂ) (heo : eo = 0 ∨ eo = 1)
def slL : LL →ₛₗ[embLL] ℂ where
  toFun x := embLL x
  map_add' x y := map_add _ _ _
  map_smul' c x := by simp
include heo in
theorem smul_id_idem : (eo • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)) ∘ₗ (eo • LinearMap.id) = eo • LinearMap.id := by
  rcases heo with rfl | rfl <;> simp
include heo in
theorem smul_id_sa : (eo • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).IsSymmetric := by
  intro x y
  rcases heo with rfl | rfl <;> simp
theorem slL_basis (b : Module.Basis (Module.Free.ChooseBasisIndex LL LL) LL LL) :
    LinearIndependent ℂ (fun i => slL LL embLL (b i)) ∧
      Submodule.span ℂ (Set.range (fun i => slL LL embLL (b i))) = ⊤ := by
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex LL LL) = 1 := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, Module.finrank_self]
  obtain ⟨i0, hi0⟩ := Fintype.card_eq_one_iff.mp hcard
  have : Subsingleton (Module.Free.ChooseBasisIndex LL LL) := ⟨fun a b => (hi0 a).trans (hi0 b).symm⟩
  have hne : slL LL embLL (b i0) ≠ 0 := (map_ne_zero embLL).mpr (b.ne_zero i0)
  refine ⟨LinearIndependent.of_subsingleton i0 hne, ?_⟩
  rw [eq_top_iff]
  intro z _
  have hz : z = (z / slL LL embLL (b i0)) • slL LL embLL (b i0) := by
    rw [smul_eq_mul, div_mul_cancel₀ _ hne]
  rw [hz]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i0, rfl⟩)
abbrev baseRankLevelData : Rows.Data R0 :=
  { toyRowsOfNumberField LL embLL P Tau hTau Dst sha hsha cg hcg with
    EE := ℂ
    instEE := inferInstance
    instEEi := inferInstance
    instEEf := inferInstance
    Drows := 1
    onb := OrthonormalBasis.singleton (Fin 1) ℂ
    Dall := 1
    D_eq := by simp
    EE0 := ℂ
    instEE0 := inferInstance
    instEE0i := inferInstance
    instEE0f := inferInstance
    D0 := 1
    onb0 := OrthonormalBasis.singleton (Fin 1) ℂ
    FT := Unit
    instFT := inferInstance
    instFTd := inferInstance
    ft := fun _ => ()
    ft0 := fun _ => ()
    Amb := fun _ => ℂ
    instAmb := fun _ => inferInstance
    instAmbi := fun _ => inferInstance
    instAmbf := fun _ => inferInstance
    Mult := fun _ _ => ℂ
    instMult := fun _ _ => inferInstance
    instMulti := fun _ _ => inferInstance
    instMultf := fun _ _ => inferInstance
    multZero := fun _ => LinearIsometryEquiv.refl ℂ ℂ
    multTop := fun _ => LinearIsometryEquiv.refl ℂ ℂ
    io := fun _ _ => LinearMap.id
    Mtilde := fun _ => oneOLat _
    eOp := fun _ => eo • LinearMap.id
    eOp_idem := fun _ => smul_id_idem eo heo
    eOp_sa := fun _ => smul_id_sa eo heo
    Mu := fun _ => ℂ
    instMu := fun _ => inferInstance
    instMui := fun _ => inferInstance
    instMuf := fun _ => inferInstance
    perCol := fun _ _ φ F => (period2 Tau).PtilCol (fun _ _ => φ) F
    Bu := fun _ φ F => φ * F
    Mj := fun _ => ℂ
    instMj := fun _ => inferInstance
    instMji := fun _ => inferInstance
    instMjf := fun _ => inferInstance
    MjLat := fun _ => oneOLat _
    Mt := fun _ _ => ℂ
    instMt := fun _ _ => inferInstance
    instMti := fun _ _ => inferInstance
    instMtf := fun _ _ => inferInstance
    MtLat := fun _ _ => oneOLat _
    MtL := fun _ _ => LL
    instMtL := fun _ _ => inferInstance
    instMtLm := fun _ _ => inferInstance
    jMt := fun _ _ => slL LL embLL
    jMt_basis := fun _ _ b => slL_basis LL embLL b
    MtLat_sub := fun _ _ x hx => ⟨1, by
      rw [Finset.mem_singleton.mp hx]; exact map_one embLL⟩
    eMt := fun _ _ => eo • LinearMap.id
    eMt_idem := fun _ _ => smul_id_idem eo heo
    eMt_sa := fun _ _ => smul_id_sa eo heo
    eMt_LL := fun _ _ x => by rcases heo with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨x, by simp⟩]
    thetaP := fun _ _ => LinearMap.id
    isot := fun _ _ => ⊤
    lamP := fun _ _ _ => 1 }
end Rows
section Div
variable (K : Type) [Field K] [NumberField K] [StarRing K]
def bk2 : (Fin 1 → K) →ₗ[K] Module.Dual K (Fin 1 → K) :=
  LinearMap.mk₂ K (fun φ x => φ 0 * x 0) (by intros; simp [add_mul]) (by intros; simp [mul_assoc])
    (by intros; simp [mul_add]) (by intros; simp; ring)
abbrev div2 : DivData K Unit :=
  { toyZeroLatticeDatum K with
    RR := oneHLat K
    Nu := fun _ => oneHLat K
    Bk := fun _ => bk2 K
    h := fun _ => 0
    HH := sFrame (fun _ : Unit => oneHLat K) (fun _ => 0) + (oneHLat K).muMax
    HH_ge := le_refl _
    Dall := 1 }
end Div
section S
variable {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (sig : E →ₐ[F] E) {Word Tau : Type} [Subsingleton Word] (hc : Word → Tau → HCParam R)
abbrev sData2 (Del : ℚ) (hDel : 0 < Del)
    (hgap : ∀ (w : Word) (τ : Tau) (l : ℕ) (h : l + 1 < R.k - 1),
      (hc w τ).v ⟨l, by omega⟩ - (hc w τ).v ⟨l + 1, h⟩ = 4 * Del)
    (hlet : ∀ (w : Word) (τ : Tau) (l : ℕ) (h : l < R.k - 2),
      (hc w τ).u ⟨l + 1, by omega⟩ = (hc w τ).v ⟨l, by omega⟩ - 1 / 2)
    (loc : ∀ p, Formalism.MainNotions.S.Loc.LocAt F E sig p) :
    Formalism.MainNotions.S.Draft.SData R F E sig Word Tau hc :=
  { toySData sig hc Del hDel hgap hlet loc with
    HH := ℂ
    hhN := inferInstance
    hhI := inferInstance
    hhF := inferInstance
    Cu := fun _ => ℂ
    cuN := fun _ => inferInstance
    cuI := fun _ => inferInstance
    cuF := fun _ => inferInstance
    Pu := fun _ => ContinuousLinearMap.id ℂ ℂ
    aTerm := fun _ _ t => t.elim }
end S
def conjLI : ℂ →ₗᵢ⋆[ℂ] ℂ :=
  ⟨{ toFun := starRingEnd ℂ, map_add' := map_add _, map_smul' := fun c z => by simp }, fun z => by simp⟩
section Forms
variable (Tau : Type) [Fintype Tau] (T : ℕ) [hT : Fact T.Prime]
  {LL : Type} [Field LL] [NumberField LL] [StarRing LL] (embLL : LL →+* ℂ)
  (Pl : Rows.Places LL) (hTau : Fintype.card Tau = R0.f) (Dst : ℝ) (hD : 0 < Dst)
def forms2 : MemberForms LL embLL Pl Tau (fun _ => hc0) (chain1 Tau) (baseColumnsAt Tau T Dst hD)
    (period2 Tau) :=
  { forms1 Tau T embLL Pl hTau Dst hD with }
end Forms
end Formalism.BasicNotions.Examples₂.ND


