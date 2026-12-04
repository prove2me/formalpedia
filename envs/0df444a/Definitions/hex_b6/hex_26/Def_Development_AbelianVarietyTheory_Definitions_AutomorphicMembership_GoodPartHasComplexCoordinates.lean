-- Prove2me | Definitions.hex_b6.hex_26.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodPartHasComplexCoordinates
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T12:47:37.755543+00:00
-- url     : https://prove2.me/theorems/b626a7b7-9ea5-50c6-875d-b710b6bca656
-- title:
--   Good Part Has Complex Coordinates
-- statement:
--   Definitions and structural lemmas for Good Part Has Complex Coordinates, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/GoodPartHasComplexCoordinates.lean

import Mathlib
import Definitions.hex_92.hex_c5.Def_Formalism_LocalToGlobal_IndefiniteReal_PartsOrth
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_14.hex_4d.Def_Formalism_LocalToGlobal_IndefiniteReal_IsometricPeriodsOfHypotheses
import Definitions.hex_dc.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_LiftCoordinatesInGoodPartOfDefinite
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_c4.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeOpEqSpanOfFormsTie
import Definitions.hex_6d.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RangeGoodProjectorEqRangeGoodCoordinates
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_da.hex_73.Thm_Formalism_L2_Host_Frame_emb_eq
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc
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
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.Frame.iso_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
namespace GlobalTheory.Mem.SJ
open Formalism.BasicNotions Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Links NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Bs : DefBase D.what₂.LL} {A : DefAmb Bs}
structure Read (D : D7) {Bs : DefBase D.what₂.LL} {A : DefAmb Bs} (X : CxData A) (fc : DefSub A → DefFace Bs) (s : Bool) where

  wU : D.what₂.Word → (fc X.zs).Dc.Mem

  eNu : ∀ u, (Fin ((fc X.zs).Dc.a (wU u)) → D.what₂.LL) ≃ₗ[D.what₂.LL] (D.div.Nu u).V

  eRR : (Fin ((lv (fc X.zs) true).dQ Bs.μ0) → D.what₂.LL) ≃ₗ[D.what₂.LL] D.div.RR.V

  jV : (Fin ((fc X.zs).Df1.nV Bs.μ0) → D.what₂.LL) →ₛₗ[D.what₂.embLL] D.what₂.Amb D.what₂.mu0

  v0 : Bs.v0 = InfinitePlace.mk D.what₂.embLL

  twist : ∀ a, Bs.v0.embedding a = cj s (D.what₂.embLL a)
variable {X : CxData A} {fc : DefSub A → DefFace Bs} {s : Bool}
structure Seam (R : Read D X fc s) (cr : Crd A fc) where

  cφ : ∀ u, D.what₂.Mu u ≃ₗ[ℂ] (Fin ((fc X.zs).Dc.a (R.wU u)) → ℂ)

  cF : (Fin ((fc X.zs).Df1.nV Bs.μ0) → ℂ) →ₗ[ℂ] D.what₂.Amb D.what₂.mu0

  eR : D.what₂.EE →ₛₗ[cj s] X.EE

  cφ_eq : ∀ u x, (cφ u).symm (cpt D.what₂.embLL x) = D.jN u (R.eNu u x)

  cF_eq : ∀ y, cF (cpt D.what₂.embLL y) = R.jV y

  eR_eq : ∀ y, eR (D.jEE (R.eRR y)) = X.iC cr true Bs.μ0 (cpt Bs.v0.embedding y)
namespace Read
variable (R : Read D X fc s)
def DcPt : Prop :=
  ∀ u x y, D.what₂.embLL ((fc X.zs).Dc.Pt (R.wU u) Bs.μ0 x y) = D.what₂.perCol u D.what₂.mu0 (D.jN u (R.eNu u x)) (R.jV y)
def ReadingFormsSpanGoodSubspace : Prop := Submodule.span ℂ (Set.range R.jV) = D.what₂.V0 D.what₂.mu0
def IotaRd (cr : Crd A fc) : Prop :=
  ∀ y, D.what₂.iota D.what₂.mu0 (R.jV y) =
    D.jEE (R.eRR ((X.rowMat cr true Bs.μ0).mulVec (((lv (fc X.zs) true).Pq Bs.μ0).mulVec y)))
def NuTie : Prop := ∀ u, ∃ L, HLatTie (D.div.Nu u) L ((fc X.zs).Dc.Xc (R.wU u)) (R.eNu u)
def RRTie (cr : Crd A fc) : Prop := ∃ L, HLatTie D.div.RR L (X.XE cr true) R.eRR
end Read
structure CxFacts (X : CxData A) {fc : DefSub A → DefFace Bs} (cr : Crd A fc)
    (eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → D.what₂.LL) →ₗ[D.what₂.LL] A.FR t) : Prop where

  wf : (fc X.zs).Df1.WF

  h2 : X.H2 cr true

  pos : X.H4pos

  theta : ∀ y, X.Θ Bs.μ0 (X.jR Bs.μ0 (eV Bs.μ0 y)) =
    X.Θ Bs.μ0 (X.jR Bs.μ0 (cr.toR X.zs true Bs.μ0 (((fc X.zs).Df1.Pq Bs.μ0).mulVec y)))
def cjv (s : Bool) {n : ℕ} (x : Fin n → ℂ) : Fin n → ℂ := fun i => cj s (x i)
namespace Seam
variable {R : Read D X fc s} {cr : Crd A fc} (M : Seam R cr)
def ChainTie : Prop :=
  ∀ u (x : Fin ((fc X.zs).Dc.a (R.wU u)) → D.what₂.LL) (y : Fin ((fc X.zs).Df1.nV Bs.μ0) → D.what₂.LL),
    D.what₂.perCol u D.what₂.mu0 ((M.cφ u).symm (cpt D.what₂.embLL x)) (M.cF (cpt D.what₂.embLL y)) =
      D.what₂.embLL ((fc X.zs).Dc.Pt (R.wU u) Bs.μ0 x y)
def GoodPartHasComplexCoordinates : Prop := D.what₂.V0 D.what₂.mu0 ≤ LinearMap.range M.cF
def RowTie (eV : ∀ t, (Fin ((fc X.zs).Df1.nV t) → D.what₂.LL) →ₗ[D.what₂.LL] A.FR t) : Prop :=
  (∀ F, M.eR F ∈ X.EEl true) ∧ (∀ e ∈ X.EEl true, ∃ F, M.eR F = e) ∧ (∃ c : ℝ, 0 < c ∧ ∀ F, ‖M.eR F‖ = c * ‖F‖) ∧
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ y : Fin ((fc X.zs).Df1.nV Bs.μ0) → D.what₂.LL,
      X.Θ Bs.μ0 (X.jR Bs.μ0 (eV Bs.μ0 y)) = lam • M.eR (D.what₂.iota D.what₂.mu0 (M.cF (cpt D.what₂.embLL y)))
def ColNorm : Prop :=
  ∀ u, ∃ c : ℝ, 0 < c ∧ ∀ φ : D.what₂.Mu u, Formalism.DivisionValues.fnorm ((fc X.zs).Dc.Xc (R.wU u) Bs.v0) (cjv s (M.cφ u φ)) = c * ‖φ‖
end Seam
section Extend
theorem lin_cpt_semilinear {K E : Type} [Field K] [AddCommGroup E] [Module ℂ E] (σ : K →+* ℂ) {n : ℕ}
    (j : (Fin n → K) →ₛₗ[σ] E) (x : Fin n → K) :
    lin (fun k => j (Pi.single k 1)) (cpt σ x) = j x := by
  have hx : x = ∑ k, x k • (Pi.single k (1 : K) : Fin n → K) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  simp only [lin, cpt, Fintype.linearCombination_apply, map_sum, LinearMap.map_smulₛₗ]
theorem lin_bijective_of_form {K V E ι : Type} [Field K] [AddCommGroup V] [Module K V] [AddCommGroup E] [Module ℂ E]
    (σ : K →+* ℂ) {n : ℕ} (j : V →ₛₗ[σ] E) (b : Module.Basis ι K V) (e : (Fin n → K) ≃ₗ[K] V)
    (hb : LinearIndependent ℂ (fun i => j (b i)) ∧ Submodule.span ℂ (Set.range (fun i => j (b i))) = ⊤) :
    Function.Bijective (lin fun k => j (e (Pi.single k 1))) := by
  classical
  have hcpt : ∀ y, lin (fun k => j (e (Pi.single k 1))) (cpt σ y) = j (e y) := fun y =>
    lin_cpt_semilinear σ (j.comp e.toLinearMap) y
  have hsurj : Function.Surjective (lin fun k => j (e (Pi.single k 1))) := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← hb.2, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine LinearMap.mem_range.2 ⟨cpt σ (e.symm (b i)), ?_⟩
    rw [hcpt, LinearEquiv.apply_symm_apply]
  have : Module.Finite K V := Module.Finite.equiv e
  have : Fintype ι := FiniteDimensional.fintypeBasisIndex b
  let bE := Module.Basis.mk hb.1 hb.2.ge
  have : FiniteDimensional ℂ E := Module.Finite.of_basis bE
  have hdim : Module.finrank ℂ (Fin n → ℂ) = Module.finrank ℂ E := by
    rw [Module.finrank_fin_fun, Module.finrank_eq_card_basis bE, ← Module.finrank_eq_card_basis b,
      ← e.finrank_eq, Module.finrank_fin_fun]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsurj, hsurj⟩
def cjvL (s : Bool) (n : ℕ) : (Fin n → ℂ) →ₛₗ[cj s] (Fin n → ℂ) where
  toFun := cjv s
  map_add' x y := by funext i; simp [cjv]
  map_smul' a x := by funext i; simp [cjv]
namespace Read
variable (R : Read D X fc s)
include R in

theorem cjv_cpt_embLL {n : ℕ} (x : Fin n → D.what₂.LL) : cjv s (cpt D.what₂.embLL x) = cpt Bs.v0.embedding x := by
  funext i
  simp only [cjv, cpt]
  rw [R.twist]
def colCrd (u : D.what₂.Word) : (Fin ((fc X.zs).Dc.a (R.wU u)) → ℂ) ≃ₗ[ℂ] D.what₂.Mu u :=
  LinearEquiv.ofBijective _ (lin_bijective_of_form D.what₂.embLL (D.jN u) (D.div.Nu u).b (R.eNu u) (D.jN_basis u))
def rowCrd : (Fin ((lv (fc X.zs) true).dQ Bs.μ0) → ℂ) ≃ₗ[ℂ] D.what₂.EE :=
  LinearEquiv.ofBijective _ (lin_bijective_of_form D.what₂.embLL D.jEE D.div.RR.b R.eRR D.jEE_basis)
theorem rowCrd_cpt (y : Fin ((lv (fc X.zs) true).dQ Bs.μ0) → D.what₂.LL) :
    R.rowCrd (cpt D.what₂.embLL y) = D.jEE (R.eRR y) := by
  simp only [rowCrd, LinearEquiv.ofBijective_apply]
  exact lin_cpt_semilinear _ (D.jEE.comp R.eRR.toLinearMap) y
def seam (cr : Crd A fc) : Seam R cr where
  cφ u := (R.colCrd u).symm
  cF := lin fun k => R.jV (Pi.single k 1)
  eR := (X.iC cr true Bs.μ0).comp ((cjvL s _).comp R.rowCrd.symm.toLinearMap)
  cφ_eq u x := lin_cpt_semilinear D.what₂.embLL ((D.jN u).comp (R.eNu u).toLinearMap) x
  cF_eq y := lin_cpt_semilinear _ _ y
  eR_eq y := by
    show X.iC cr true Bs.μ0 (cjv s (R.rowCrd.symm _)) = _
    rw [← R.rowCrd_cpt, LinearEquiv.symm_apply_apply, R.cjv_cpt_embLL]
instance (cr : Crd A fc) : Inhabited (Seam R cr) := ⟨R.seam cr⟩
end Read
end Extend
section Untwisted
variable {R : Read D X fc false} {cr : Crd A fc} (M : Seam R cr)
namespace Seam
def eRLin : D.what₂.EE →ₗ[ℂ] X.EE := M.eR
end Seam
end Untwisted
section OfTie
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
def castForms {a b : D.what₂.Tup} (h : a = b) : D.what₂.Amb a →ₗ[ℂ] D.what₂.Amb b := h ▸ LinearMap.id
variable (F : Face D A) (X : CxData A.fam.amb) {S₀ : IndefData (A.side F.P0 F.ψ0 X.zs)} {X₀ : BaseLevelRowSide D}
  (I : DivisionCompatibilityData D A F.P0 F.ψ0 F.P1 F.ψ1 X.zs S₀ (X.data F.cr true) X₀ (F.Dc X.zs))
def Read.ofTie (h : TupTie D A S₀ I.tup) : Read D X F.fc (twAt D.what₂.embLL A.v0) where
  wU := I.wU
  eNu := I.eNu
  eRR := I.eRR
  jV := (castForms h.mu0).comp ((I.jA A.μ0).comp (rV0 D A F.P1 F.ψ1 A.μ0).mulVecLin)
  v0 := h.v0
  twist a := by
    have h1 := emb_eq D.what₂.embLL A.v0 a
    rw [sgAt_mk _ h.v0] at h1
    exact h1
variable {Sp : SPer (F.Dc X.zs)} {C : ColData (F.Dc X.zs) Sp (X.data F.cr true)}
  {NuC : ∀ u, Submodule (𝓞 D.what₂.LL) (Fin ((F.Dc X.zs).a u) → D.what₂.LL)}
end OfTie
section Place
section Block
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  (B : BlockDat K G Pl0) (ℓ : Lvl K G)
def placeGood : (Fin (B.nV ℓ) → K) →ₗ[K] B.S.Forms :=
  (B.S.basis.equivFun.symm : (Fin B.S.dim → K) →ₗ[K] B.S.Forms) ∘ₗ (B.vE ℓ).mulVecLin
end Block
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m} (F : Face D A)
def goodSubspaceCoordinateMap (Zs : DefSub A.fam.amb) (t : T) : (Fin ((F.fc Zs).Df1.nV t) → D.what₂.LL) →ₗ[D.what₂.LL] A.fam.amb.FR t :=
  placeGood (A.fam.R t) (A.fam.lvl F.P1 F.ψ1)
variable (X : CxData A.fam.amb) {n : ℕ}
end Place
example : cjv true ![Complex.I] = ![-Complex.I] := by
  funext i; fin_cases i; simp [cjv, cj]
example {n : ℕ} (x : Fin n → ℂ) : cjv false x = x := rfl
example (R : Read D X fc s) (cr : Crd A fc) (h : R.ReadingFormsSpanGoodSubspace) : (R.seam cr).GoodPartHasComplexCoordinates := by
  rw [Seam.GoodPartHasComplexCoordinates, ← h, Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  exact ⟨_, (R.seam cr).cF_eq y⟩
end GlobalTheory.Mem.SJ
end


