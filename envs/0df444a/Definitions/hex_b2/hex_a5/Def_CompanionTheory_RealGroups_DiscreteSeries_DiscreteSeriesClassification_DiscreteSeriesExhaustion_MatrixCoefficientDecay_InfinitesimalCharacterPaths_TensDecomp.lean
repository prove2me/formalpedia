-- Prove2me | Definitions.hex_b2.hex_a5.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
-- name    : CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_InfinitesimalCharacterPaths_TensDecomp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T21:12:05.400399+00:00
-- url     : https://prove2.me/theorems/b2a56eed-c3d7-58d8-bbf1-07c127c63e64
-- title:
--   Tens Decomp
-- statement:
--   Definitions and structural lemmas for Tens Decomp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/DiscreteSeries/DiscreteSeriesClassification/DiscreteSeriesExhaustion/MatrixCoefficientDecay/InfinitesimalCharacterPaths/TensDecomp.lean

import Definitions.hex_df.hex_b6.Def_CompanionTheory_RealGroups_DiscreteSeries_DiscreteSeriesClassification_DiscreteSeriesExhaustion_MatrixCoefficientDecay_KeepsMul
import Definitions.hex_68.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CapelliDetBlockLeviCongrModUpperBlockIdealStatement
import Theorems.hex_f3.hex_90.Thm_CompanionTheory_D_DSIC_lift_apply
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_52.hex_c9.Thm_GlobalTheory_CMVal_coe_latticeSub
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_CG_hasCentChar_mk
import Theorems.hex_ee.hex_27.Thm_GlobalTheory_CuspRep_CG_hasSat_mk
import Theorems.hex_cc.hex_49.Thm_GlobalTheory_CuspRep_CGu_equivChar_symm_val
import Theorems.hex_ba.hex_59.Thm_GlobalTheory_CuspRep_CGu_equivChar_val
import Theorems.hex_e2.hex_c2.Thm_GlobalTheory_CuspRep_lie_apply
import Theorems.hex_b6.hex_9e.Thm_GlobalTheory_FiniteGL_genericLine_apply
import Theorems.hex_ac.hex_dd.Thm_GlobalTheory_FiniteGL_mirabInduced_apply
import Theorems.hex_c5.hex_16.Thm_GlobalTheory_FiniteGL_restrictMirab_apply
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_LGrp_IsRatIn_shift
import Theorems.hex_29.hex_89.Thm_GlobalTheory_LGrp_checkFun_apply
import Theorems.hex_c8.hex_ac.Thm_GlobalTheory_LGrp_checkFun_checkFun
import Theorems.hex_d1.hex_ea.Thm_GlobalTheory_LGrp_lFactor_singleton
import Theorems.hex_66.hex_1f.Thm_GlobalTheory_LGrp_lFactor_zero
import Theorems.hex_c1.hex_36.Thm_GlobalTheory_LocGL_msupp_add
import Theorems.hex_26.hex_bd.Thm_GlobalTheory_LocGL_msupp_singleton
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
import Theorems.hex_a1.hex_9b.Thm_Reformulated_TransposeInverseTheory_coe_transposeInv
import Theorems.hex_69.hex_6f.Thm_Reformulated_TransposeInverseTheory_transposeInv_symm
import Theorems.hex_3a.hex_fb.Thm_Reformulated_TransposeInverseTheory_transposeInv_transposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.DSIC.lift_apply
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.CMVal.coe_latticeSub
attribute [local simp] GlobalTheory.CuspRep.CG.hasCentChar_mk
attribute [local simp] GlobalTheory.CuspRep.CG.hasSat_mk
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_symm_val
attribute [local simp] GlobalTheory.CuspRep.CGu.equivChar_val
attribute [local simp] GlobalTheory.CuspRep.lie_apply
attribute [local simp] GlobalTheory.FiniteGL.genericLine_apply
attribute [local simp] GlobalTheory.FiniteGL.mirabInduced_apply
attribute [local simp] GlobalTheory.FiniteGL.restrictMirab_apply
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.LGrp.checkFun_apply
attribute [local simp] GlobalTheory.LGrp.checkFun_checkFun
attribute [local simp] GlobalTheory.LGrp.lFactor_singleton
attribute [local simp] GlobalTheory.LGrp.lFactor_zero
attribute [local simp] GlobalTheory.LocGL.msupp_add
attribute [local simp] GlobalTheory.LocGL.msupp_singleton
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
attribute [local simp] Reformulated.TransposeInverseTheory.coe_transposeInv
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_symm
attribute [local simp] Reformulated.TransposeInverseTheory.transposeInv_transposeInv


set_option autoImplicit false
noncomputable section
open Finset
namespace CompanionTheory.RgExh.Dec.J
open CompanionTheory.RgExh CompanionTheory.RgExh.Dec Formalism.REAL ReciprocityTheory.ChartRestriction.DS GlobalTheory.SmGL
variable {n : ℕ}
structure Filt (X : GMod n) (A : Matrix (Fin n) (Fin n) ℂ) where
  N : ℝ → Submodule ℂ X.V
  mono : ∀ s s', s ≤ s' → N s ≤ N s'
  top : ∃ s, N s = ⊤
  shift : ∀ (Y : Matrix (Fin n) (Fin n) ℂ) (k : ℤ), A * Y - Y * A = (k : ℂ) • Y →
    ∀ s, ∀ u ∈ N s, actM X.E Y u ∈ N (s + k)
  eig : ∀ s s', s' < s → N s = ⊤ → ∀ (z : ℂ) (u : X.V), u ∉ N s' → actM X.E A u - z • u ∈ N s' →
    s' ≤ z.re ∧ z.re < s
def contraE (X : GMod n) (a b : Fin n) : Module.End ℂ (Module.Dual ℂ X.V) := -(X.E a b).dualMap
def W {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ} (F : Filt X A) : Submodule ℂ (Module.Dual ℂ X.V) where
  carrier := {φ | ∃ s, ∀ u ∈ F.N s, φ u = 0}
  add_mem' := by
    rintro φ ψ ⟨s, hs⟩ ⟨t, ht⟩
    refine ⟨min s t, fun u hu => ?_⟩
    simp [hs u (F.mono _ _ (min_le_left s t) hu), ht u (F.mono _ _ (min_le_right s t) hu)]
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c φ ⟨s, hs⟩
    exact ⟨s, fun u hu => by simp [hs u hu]⟩
def dims (n j : ℕ) : Fin 3 → ℕ := ![j, n - 2 * j, j]
structure GradBasis (A : Matrix (Fin n) (Fin n) ℂ) where
  U : Matrix (Fin n) (Fin n) ℂ
  Ui : Matrix (Fin n) (Fin n) ℂ
  hU : U * Ui = 1
  hUi : Ui * U = 1
  j : ℕ
  hj : ∑ i, dims n j i = n
  eq : A = U * Matrix.diagonal (fun p => ((![-1, 0, 1] : Fin 3 → ℂ) ((stdBlocks (dims n j) hj).symm p).1)) * Ui
def bl {A : Matrix (Fin n) (Fin n) ℂ} (B : GradBasis A) (p : Fin n) : Fin 3 := ((stdBlocks (dims n B.j) B.hj).symm p).1
def Eb (X : GMod n) {A : Matrix (Fin n) (Fin n) ℂ} (B : GradBasis A) (p q : Fin n) : Module.End ℂ X.V :=
  actM X.E (B.U * Matrix.single p q 1 * B.Ui)
def Qb (X : GMod n) {A : Matrix (Fin n) (Fin n) ℂ} (B : GradBasis A) (i : Fin 3) (Y : ℂ) : Module.End ℂ X.V :=
  qdet (fun p q : Fin (dims n B.j i) => Eb X B (stdBlocks (dims n B.j) B.hj ⟨i, p⟩) (stdBlocks (dims n B.j) B.hj ⟨i, q⟩))
    (Y + ((dims n B.j i : ℂ) - 1) / 2 - (modExp (fun i => Fin (dims n B.j i)) i : ℂ) / 2)
def IsLabel (j : ℕ) (L : Fin n → Fin 3) : Prop := ∀ i, (univ.filter fun s => L s = i).card = dims n j i
def plab (χ : Fin n → ℂ) (L : Fin n → Fin 3) (i : Fin 3) (Y : ℂ) : ℂ := ∏ s ∈ univ.filter (fun s => L s = i), (Y + χ s)
def deg (χ : Fin n → ℂ) (L : Fin n → Fin 3) : ℂ :=
  ∑ s ∈ univ.filter (fun s => L s = 2), χ s - ∑ s ∈ univ.filter (fun s => L s = 0), χ s
def PP {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ} (F : Filt X A) (B : GradBasis A) (χ : Fin n → ℂ)
    (Λ : Set (Fin n → Fin 3)) : Prop :=
  ∀ W' : Submodule ℂ (Module.Dual ℂ X.V), W' ≤ W F → (∀ a b, ∀ φ ∈ W', contraE X a b φ ∈ W') → W' ≠ W F →
    ∃ φ ∈ W F, φ ∉ W' ∧ (∀ p q, bl B p < bl B q → (Eb X B p q).dualMap φ ∈ W') ∧
      ∃ L ∈ Λ, IsLabel B.j L ∧ ∀ i Y, φ ∘ₗ Qb X B i Y - plab χ L i Y • φ ∈ W'
def move (χ : Fin n → ℂ) (Λ : Set (Fin n → Fin 3)) (s : Fin n) : Set (Fin n → Fin 3) :=
  {L' | ∃ L ∈ Λ, ∃ r, χ r = χ s ∧ L' = L ∘ Equiv.swap r s}
def SandStep {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ} (F : Filt X A) (z : ℂ) (F'' : Filt (step X z) A) : Prop :=
  ∀ s (u : stepSub X z), ((∀ i, (u : Fin n → X.V) i ∈ F.N (s - 1)) → u ∈ F''.N s) ∧
    (u ∈ F''.N s → ∀ i, (u : Fin n → X.V) i ∈ F.N (s + 1))
def IsCoefFam (ε : Fin n → Bool) (X : GMod n) {ι : Type} (c : ι → X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) : Prop :=
  (∀ i u (Y : Matrix (Fin n) (Fin n) ℂ), Formalism.REAL.inG ε Y → ∀ g, Formalism.REAL.inUJ ε g →
    HasDerivAt (fun t : ℝ => c i u (g * NormedSpace.exp ((t : ℂ) • Y))) (c i (actM X.E Y u) g) 0) ∧
  ∀ i, ∃ l : Fin n → Fin n → ι →₀ ℂ, ∀ (a b : Fin n) (u : X.V) (g : Matrix (Fin n) (Fin n) ℂ), Formalism.REAL.inUJ ε g →
    c i (X.E a b u) g = ∑ c', ∑ d, (g * Matrix.single a b (1 : ℂ) * g⁻¹ : Matrix (Fin n) (Fin n) ℂ) c' d *
      (l c' d).sum fun i' r => r * c i' u g
def moveIter : (Fin n → ℂ) → Set (Fin n → Fin 3) → List (Fin n) → Set (Fin n → Fin 3)
  | _, Λ, [] => Λ
  | χ, Λ, s :: ss => moveIter (χ + Pi.single s 1) (move χ Λ s) ss
def TensDecomp : Prop :=
  ∀ (n : ℕ) (X : GMod n) (χ : Fin n → ℂ), HasChar X χ → ⨆ r, stepSub X (χ r) = ⊤
def ConjQdet : Prop :=
  ∀ (n : ℕ) (X : GMod n) (U Ui : Matrix (Fin n) (Fin n) ℂ), U * Ui = 1 → Ui * U = 1 → ∀ u : ℂ,
    qdet (fun p q => actM X.E (U * Matrix.single p q 1 * Ui)) u = qdet X.E u
def LocFinA {X : GMod n} {A : Matrix (Fin n) (Fin n) ℂ} (F : Filt X A) : Prop :=
  ∀ t : ℝ, ∃ q : Polynomial ℂ, q.Monic ∧ ∀ u : X.V, Polynomial.aeval (actM X.E A) q u ∈ F.N t
def Start1 : Prop :=
  ∀ (n : ℕ) (X : GMod n) (A : Matrix (Fin n) (Fin n) ℂ) (F : Filt X A) (B : GradBasis A) (χ : Fin n → ℂ),
    LocFinA F → HasChar X χ → F.N (-rhoA A) = ⊤ → PP F B χ {L | IsLabel B.j L ∧ (deg χ L).re < 0}
def Transport : Prop :=
  StepChar → TensDecomp → ∀ (n : ℕ) (X : GMod n) (A : Matrix (Fin n) (Fin n) ℂ) (F : Filt X A) (B : GradBasis A) (χ : Fin n → ℂ) (s : Fin n)
    (F'' : Filt (step X (χ s)) A) (Λ : Set (Fin n → Fin 3)),
    HasChar X χ → (∀ r, χ r ≠ χ s + 1) → SandStep F (χ s) F'' → PP F B χ Λ → PP F'' B (χ + Pi.single s 1) (move χ Λ s)
def Degree : Prop :=
  ∀ (n : ℕ) (X : GMod n) (A : Matrix (Fin n) (Fin n) ℂ) (F : Filt X A) (B : GradBasis A) (χ : Fin n → ℂ)
    (Λ : Set (Fin n → Fin 3)) (c : ℝ), LocFinA F → HasChar X χ → PP F B χ Λ → (∀ L ∈ Λ, (deg χ L).re < c + rhoA A) → F.N c = ⊤
def LocFin : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (X : GMod n) (A : Matrix (Fin n) (Fin n) ℂ) (F : Filt X A) (χ : Fin n → ℂ),
    IsGrad ε A → HasChar X χ → LocFinA F
def Basis : Prop := ∀ (n : ℕ) (ε : Fin n → Bool) (A : Matrix (Fin n) (Fin n) ℂ), IsGrad ε A → Nonempty (GradBasis A)
def FamFilt : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (X : GMod n) (ι : Type) (c : ι → X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ))
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : MeasureTheory.Measure (ReciprocityTheory.ChartRestriction.DS.S7.UJ ε)),
    IsCoefFam ε X c → IsGrad ε A → IsParHaar ε A μ → (∃ s, ∀ u, u ∈ NSet ε c A μ s) →
      ∃ F : Filt X A, ∀ s u, u ∈ F.N s ↔ u ∈ NSet ε c A μ s
def StepFam : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (X : GMod n) (ι : Type) (c : ι → X.V →ₗ[ℂ] (Matrix (Fin n) (Fin n) ℂ → ℂ)) (z : ℂ)
    (A : Matrix (Fin n) (Fin n) ℂ) (μ : MeasureTheory.Measure (ReciprocityTheory.ChartRestriction.DS.S7.UJ ε)),
    IsCoefFam ε X c → IsGrad ε A →
      IsCoefFam ε (step X z) (fun p : ι × Fin n => stepCoef X z (c p.1) p.2) ∧
      ∀ s (u : stepSub X z),
        ((∀ i, (u : Fin n → X.V) i ∈ NSet ε c A μ (s - 1)) → u ∈ NSet ε (fun p : ι × Fin n => stepCoef X z (c p.1) p.2) A μ s) ∧
        (u ∈ NSet ε (fun p : ι × Fin n => stepCoef X z (c p.1) p.2) A μ s → ∀ i, (u : Fin n → X.V) i ∈ NSet ε c A μ (s + 1))
def BaseFam : Prop :=
  ∀ (n : ℕ) (ε : Fin n → Bool) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)) (D : Submodule ℂ H) (E : Fin n → Fin n → Module.End ℂ D)
    (hK : CompanionTheory.D.LK.IsKMod ε σ D E), Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ →
      IsCoefFam ε ⟨D, E, hK.gl⟩ (fun ξ : D => baseCoef σ D (ξ : H))
def LabelTrack : Prop :=
  ∀ (n : ℕ) (χ : Fin n → ℂ) (ss : List (Fin n)) (B : ℝ) (j : ℕ), GoodPath χ ss → FarLabels χ (pathEnd χ ss) B →
    ∀ L ∈ moveIter χ {L | IsLabel j L ∧ (deg χ L).re < 0} ss, (deg (pathEnd χ ss) L).re < -B
end CompanionTheory.RgExh.Dec.J


