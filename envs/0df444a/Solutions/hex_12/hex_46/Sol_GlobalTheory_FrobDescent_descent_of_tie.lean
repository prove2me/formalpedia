-- Prove2me | solution 1 for GlobalTheory.FrobDescent.descent_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:07:48.46597+00:00
-- url     : https://prove2.me/submissions/30a0b84c-e983-41c3-978e-14609809c628

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_eb.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroEqZeroIff
import Definitions.hex_fa.hex_29.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootEqOfNormLt
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Definitions.hex_aa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicLevelSubgroupMemWachSubgroups
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeOfFrobeniusEquationCyclotomicFixed
import Theorems.hex_76.hex_fc.Thm_GlobalTheory_FrobDescent_io_mem
import Theorems.hex_16.hex_90.Thm_GlobalTheory_FrobDescent_approx_step
import Theorems.hex_d9.hex_2a.Thm_GlobalTheory_FrobDescent_padic_step
import Theorems.hex_54.hex_b2.Thm_GlobalTheory_FrobDescent_const_dvd
import Theorems.hex_9b.hex_4c.Thm_GlobalTheory_FrobDescent_coeff_dvd
import Theorems.hex_06.hex_38.Thm_GlobalTheory_FrobDescent_sat_of
import Theorems.hex_fb.hex_af.Thm_GlobalTheory_FrobDescent_near_zero_of
import Theorems.hex_e5.hex_18.Thm_GlobalTheory_FrobDescent_eq_of_near
import Theorems.hex_4a.hex_11.Thm_GlobalTheory_FrobDescent_mem_modSub_of_limit
import Theorems.hex_e5.hex_b5.Thm_GlobalTheory_FrobDescent_ioE_fixed
import Theorems.hex_91.hex_40.Thm_P2M_GlobalTheory_FrobDescent_ioE___ea100504e991
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_70.hex_f3.Thm_GlobalTheory_Decompl_crd_tmul
import Theorems.hex_7f.hex_ed.Thm_GlobalTheory_EtaleExact_ioE_injective
import Theorems.hex_d5.hex_cc.Thm_GlobalTheory_TorsionBoundCompare_iter_sc_cst
import Theorems.hex_99.hex_9c.Thm_P2M_GlobalTheory_TorsionBoundCompare_ioE___8e398c9e3dbc
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_30.hex_e8.Thm_Reformulated_AutPerF_BcrisPlus_liftFracWitt_algebraMap
import Theorems.hex_aa.hex_eb.Thm_Reformulated_AutPerF_BcrisPlus_theta_algebraMap
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_cc.hex_11.Thm_Reformulated_AutPerF_Bcris_toBdR_algebraMap_padic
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
import Theorems.hex_81.hex_a5.Thm_Reformulated_AutPerF_Bst_monodromy_u
import Theorems.hex_a7.hex_f0.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_C
import Theorems.hex_93.hex_32.Thm_Reformulated_AutPerF_Bst_polynomialEquiv_X
import Theorems.hex_1c.hex_d6.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap
import Theorems.hex_9e.hex_63.Thm_Reformulated_AutPerF_Bst_toBdR_algebraMap_padic
import Theorems.hex_1b.hex_8b.Thm_Reformulated_AutPerF_Bst_toBdR_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_b4.hex_18.Thm_Reformulated_AutPerF_PFlat_div_self
import Theorems.hex_e4.hex_d8.Thm_Reformulated_AutPerF_PFlat_twist_div
import Theorems.hex_e5.hex_ba.Thm_Reformulated_AutPerF_PFlat_twist_div_self
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_0e.hex_48.Thm_Reformulated_AutPerF_thetaC_algClToBdRPlus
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
attribute [local simp] GlobalTheory.Decompl.crd_tmul
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.Bcris.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BcrisPlus.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.BcrisPlus.theta_algebraMap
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
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_u
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_C
attribute [local simp] Reformulated.AutPerF.Bst.polynomialEquiv_X
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.toBdR_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.PFlat.div_self
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div
attribute [local simp] Reformulated.AutPerF.PFlat.twist_div_self
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_algClToBdRPlus
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc GlobalTheory.Decompl
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.FrobDescent
open GlobalTheory.TorsionBoundCompare
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA]
    [Algebra O RW] {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
    (E : EtTie W RA RW inclR φR gR πA)
namespace GlobalTheory.FrobDescent
theorem _root_.solution (hO : Function.Injective (algebraMap O LL)) {p : ℕ} (hp : PD.p = p)
    (hp2 : 2 ≤ p)
    (h3 : ∀ m x, Near (inclR : RA →+* RW) p (inclR πA) m x →
      Near (inclR : RA →+* RW) p (inclR πA) (p * m) (φR x))
    (meet : ∀ x, (∀ m, Near (inclR : RA →+* RW) p (inclR πA) m x) → ∃ r, x = (p : RW) * r)
    (tf : ∀ x : RW, (p : RW) * x = 0 → x = 0)
    (sep : ∀ x : RW, (∀ k : ℕ, (p : RW) ^ k ∣ x) → x = 0)
    (hO' : ∀ c : O, (p : O) ∣ c ∨ ∃ (d : O) (k : ℕ), (p : O) = c * d ∧ (p : O) ∣ d ^ k)
    (h2 : ∀ x, (∀ g, W.resΓ g = 1 → gR g x = x) → ∀ m,
      ∃ u ∈ perfE E hO p, Near (inclR : RA →+* RW) p (inclR πA) m (x - u))
    {I : Type} [Fintype I] (M : I → I → W.EE) (c : I → W.EE) (w : I → RW)
    (hw : ∀ g, W.resΓ g = 1 → ∀ i, gR g (w i) = w i)
    (hc : ∀ i, w i = ∑ j, E.ioE (M i j) * φR (w j) + E.ioE (c i)) (i : I) :
    ∃ e, E.ioE e = w i := by
  subst hp
  haveI := PD.finK₀
  haveI : Nontrivial O := (algebraMap O LL).domain_nontrivial
  have hn : 0 < n := by rw [W.n_eq]; exact Module.finrank_pos
  haveI := W.EE_complete
  let io : W.EE →+* RW := E.ioE
  let a : LetA O n →+* W.EE := algebraMap _ _
  have hσ₀ : ∀ f, io (a f) = (inclR : RA →+* RW) (E.io f) := E.ioE_ext
  have ht : io (a letπ) = inclR πA := ioE_π E
  have hu : IsUnit (inclR πA) := ht ▸ W.EE_π.map io
  have hd : ∀ e : W.EE, ∃ f k e', e * a (letπ ^ k) - a f = (PD.p : W.EE) * e' := fun e => by
    obtain ⟨f, k, h⟩ := W.EE_dense e 1
    rw [pow_one, Ideal.mem_span_singleton] at h
    exact ⟨f, k, h⟩
  have hcoef : ∀ m f, Near (inclR : RA →+* RW) PD.p (inclR πA) m (io (a f)) →
      ∀ i, ∀ j < m, (PD.p : O) ∣ PowerSeries.coeff j (f i) := by
    refine coeff_dvd (σ := io.comp a) hσ₀ ht hu fun c h => ?_
    refine const_dvd (σ := io.comp a) hn hp2 (τ := πA) rfl h3 meet tf sep hO'
      ((GlobalTheory.EtaleExact.ioE_injective E).comp W.EE_inj) c ?_ h
    have := iter_sc_cst E hO c n
    simp only [CharP.cast_eq_zero, sub_zero] at this
    rw [RingHom.comp_apply, hσ₀]
    exact this
  let S : Subring RW := ⨅ g ∈ {g | W.resΓ g = 1},
    RingHom.eqLocus (gR g : RW →+* RW) (RingHom.id _)
  have hS : ∀ x, x ∈ S ↔ ∀ g, W.resΓ g = 1 → gR g x = x := fun x => by
    simp only [S, Subring.mem_iInf]
    rfl
  refine padic_step (io := io) (φ := (φR : RW →+* RW)) (ioE_φ E hO) tf sep
    (sat_of W.EE_π hd hcoef) S (fun e => (hS _).2 fun g hg => ioE_fixed E hO g hg e)
    (fun x hx => (hS _).2 fun g hg => ?_) M (fun c w hw hc i => ?_) c w
    (fun i => (hS _).2 fun g hg => hw g hg i) hc i
  · have := (hS _).1 hx g hg
    rw [map_mul, map_natCast] at this
    rw [← sub_eq_zero]
    apply tf
    rw [mul_sub, this, sub_self]
  · refine mem_modSub_of_limit hσ₀ ht (eq_of_near hσ₀ ht W.EE_π hd hcoef) meet _ fun m => ?_
    exact approx_step (τ := πA) rfl hu hp2 (modSub_stable PD.p (ioE_φ E hO)) h3
      (fun i j => io (M i j)) (fun i => io (c i)) w (fun i j => io_mem io _ _)
      (fun i => io_mem io _ _) (fun i j => near_zero_of hσ₀ ht hd _) hc
      (fun m i => h2 _ ((hS _).1 (hw i)) m) m i
end GlobalTheory.FrobDescent
