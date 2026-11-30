-- Prove2me | solution 1 for GlobalTheory.TwistDet.propABCD_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:40:38.78471+00:00
-- url     : https://prove2.me/submissions/7d9cb0e5-419f-4932-8a4a-d571ba656fe1

import Mathlib
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_48.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsPlaceOverMoveValCc
import Definitions.hex_a0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IndexSpanMatrixEqValDet
import Definitions.hex_61.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSubgroupIsUnit
import Definitions.hex_84.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AevalOneSubOne
import Theorems.hex_18.hex_c5.Thm_GlobalTheory_TwistDet_map_det_polyMat
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_TwistDet_exists_coord
import Theorems.hex_ef.hex_0b.Thm_GlobalTheory_TwistDet_det_factor
import Theorems.hex_9d.hex_5a.Thm_GlobalTheory_TwistDet_exists_exponent
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_TwistDet_one_tmul_injective
import Theorems.hex_33.hex_12.Thm_GlobalTheory_TwistDet_l_ne_zero
import Theorems.hex_9e.hex_bf.Thm_GlobalTheory_TwistDet_aeval_one_sub_one
import Theorems.hex_e3.hex_21.Thm_GlobalTheory_TwistDet_residue_prod_det
import Theorems.hex_3e.hex_3f.Thm_Formalism_FrobeniusOrbits_Eta_cases
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_b0.hex_da.Thm_Formalism_FrobeniusOrbits_Principal_sum_comm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e8.hex_75.Thm_GlobalTheory_TwistDet_IsSub_admissible
import Theorems.hex_d7.hex_10.Thm_GlobalTheory_TwistDet_exists_basis_fin
import Theorems.hex_98.hex_06.Thm_GlobalTheory_TwistDet_exists_isChi
import Theorems.hex_cc.hex_30.Thm_GlobalTheory_TwistDet_exists_isConjPl
import Theorems.hex_94.hex_ec.Thm_GlobalTheory_TwistDet_exists_isSub
import Theorems.hex_4c.hex_ad.Thm_GlobalTheory_TwistDet_exists_subgroup_isUnit
import Theorems.hex_cb.hex_ce.Thm_GlobalTheory_TwistDet_finite_placesOver
import Theorems.hex_27.hex_97.Thm_GlobalTheory_TwistDet_isUnit_det_of_eigen
import Theorems.hex_d7.hex_a0.Thm_GlobalTheory_TwistDet_mem_span_of_aeval_eq_zero
import Theorems.hex_e0.hex_94.Thm_GlobalTheory_TwistDet_ne_of_isSplitPl
import Theorems.hex_6b.hex_3a.Thm_GlobalTheory_TwistDet_over_refl
import Theorems.hex_91.hex_3b.Thm_GlobalTheory_TwistDet_sIdx_le_of_coords
import Theorems.hex_3e.hex_50.Thm_ReciprocityTheory_Gal_exists_isFrob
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
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwistDet
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : ℕ} {b : Bool} {n : ℕ}
variable {A : Module.End (X.O i) (Y.Fm i j b)} {bs : Fin n → Y.Fm i j b} {e : Fin n → Y.Dat i j b} {x : X.O i}
namespace GlobalTheory.TwistDet
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (N : NData D.R D.host D.what₂) (X : NTw D.R D.host D.what₂ D.LL0 N)
    (Y : NExp D.R D.host D.what₂ D.LL0 N X), ThURel Y → HeckeLaws Y → AllGood Y → Formalism.MainNotions.BlochKatoReduction.Gen.adm8 X Y → PropABCD Y := by
  intro D N X Y hTh hH hG h8 i F j b z hW hj hAB hz
  classical
  obtain ⟨-, -, -, hlat, hABle, hBst, hli, hsp, -, hAc, ⟨c, hc⟩, hT3⟩ := hAB
  obtain ⟨ch, sg, hch, h0, hrel⟩ := hTh i hW j hj b
  have hrel' : Rel Y i j b ch sg := hrel
  obtain ⟨H, hHo, hHn, hHu⟩ := exists_subgroup_isUnit Y i z (hG i hW) (h8 i hW) (hH i hW).2 hz
  obtain ⟨n, ⟨eqv⟩⟩ : ∃ n, Nonempty (Fin n ≃ ↥(F.S j b)) := ⟨_, ⟨(F.S j b).equivFin.symm⟩⟩
  let e : Fin n → Y.Dat i j b := fun a => (eqv a).1
  have he : ∀ a, e a ∈ F.S j b := fun a => (eqv a).2
  let th : Fin n → Y.Fm i j b := fun a => F.A j b (Y.th i j b (e a))
  have hthi : LinearIndependent (X.O i) th := hli.comp eqv eqv.injective
  have hthr : Set.range th = (fun a => F.A j b (Y.th i j b a)) '' ↑(F.S j b) := by
    ext w
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨e a, he a, rfl⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨eqv.symm ⟨a, ha⟩, by simp [th, e]⟩
  obtain ⟨bs, hbs, hB⟩ := exists_basis_fin hlat.1 hthi (by rw [hthr, hsp])
  have ht' : ∀ m P, ∃ t : Matrix (Fin n) (Fin n) (X.O i), HkIdx i m P →
      ∀ a, hkO Y i j b m P (bs a) = ∑ c, t c a • bs c := by
    intro m P
    by_cases h : HkIdx i m P
    · have : ∀ a, ∃ v : Fin n → X.O i, ∑ c, v c • bs c = hkO Y i j b m P (bs a) := fun a =>
        (Submodule.mem_span_range_iff_exists_fun _).1 (by
          rw [hB]
          exact hBst m P h (Submodule.mem_map_of_mem (hB ▸ Submodule.subset_span ⟨a, rfl⟩)))
      choose v hv using this
      exact ⟨Matrix.of fun c a => v a c, fun _ a => (hv a).symm⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose t ht using ht'
  rw [← hB] at hABle
  set x : X.O i := (X.l i : X.O i) ^ c with hxdef
  have hx0 : x ≠ 0 := pow_ne_zero _ (l_ne_zero i)
  have hx : ∀ M Q, (∀ P ∈ Q, IsSplitPl D.host P) → ClsQ (D := D) Q → Disjoint Q (X.S0 i) → ∀ a,
      Disjoint Q (Y.lev i j b (e a)) →
      x • Y.thU i j b Q M (e a) ∈ LinearMap.range ((F.Ball j b).subtype.rTensor _) :=
    fun M Q h1 h2 h3 a h4 => hc Q M h1 h2 h3 _ (he a) h4
  obtain ⟨m₀, hm₀⟩ : ∃ m₀ : Matrix (Fin n) (Fin n) (X.O i), ∀ a, x • th a = ∑ c, m₀ c a • bs c := by
    obtain ⟨mp, hmp⟩ := exists_coord (A := F.A j b) (e := e) (x := x) hABle (fun q : Empty => q.elim) ∅ 0
      fun a => hx 0 ∅ (by simp) (by simp [ClsQ]) (by simp) a (by simp)
    refine ⟨mp.map (MvPolynomial.coeff 0), fun a => one_tmul_injective 0 ?_⟩
    have := hmp 0 1 1 (fun x => by rw [Fintype.prod_empty]; rfl) a
    rw [h0, LinearMap.baseChange_tmul, algebraMap_smul, ← TensorProduct.tmul_smul] at this
    rw [this, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.map_apply, aeval_one_sub_one, algebraMap_smul, TensorProduct.tmul_smul, Matrix.map_apply]
  have hd₀ : m₀.det ≠ 0 := by
    intro h
    obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    have h1 : ∑ a, (v a * x) • th a = ∑ c, (m₀.mulVec v) c • bs c := by
      simp only [mul_smul, hm₀, Matrix.mulVec, dotProduct, Finset.sum_smul, Finset.smul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    rw [hv] at h1
    have h2 := Fintype.linearIndependent_iff.1 hthi _ (h1.trans (by simp))
    exact hv0 (funext fun a => (mul_eq_zero.1 (h2 a)).resolve_right hx0)
  have hco₀ : ∀ M k χ, Coord (F.A j b) bs e x ∅ M k χ (m₀.map (algebraMap (X.O i) (X.Ok i k))) := by
    intro M k χ a
    rw [h0, LinearMap.baseChange_tmul, algebraMap_smul, ← TensorProduct.tmul_smul, hm₀, TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Matrix.map_apply, algebraMap_smul, TensorProduct.tmul_smul]
  let A₀ : Finset (PlE D.host) := (finite_placesOver (D := D) D.host.hyp.1.ne_zero).toFinset ∪
    (finite_placesOver (D := D) D.host.hyp.2.1.ne_zero).toFinset ∪ (F.S j b).biUnion (Y.lev i j b)
  have hAq : placesOver D.host.E D.host.q ⊆ A₀ := fun v hv => by simp [A₀, hv]
  have hAd : placesOver D.host.E D.host.d ⊆ A₀ := fun v hv => by simp [A₀, hv]
  have hlev : ∀ a, Y.lev i j b (e a) ⊆ A₀ := fun a v hv =>
    Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨_, he a, hv⟩)
  refine ⟨H, A₀, (IsDiscreteValuationRing.addVal (X.O i) m₀.det).toNat, D.R.r * n, hHo, hHn, ?_⟩
  intro M R P d Q hM hd hA hS hQ
  have : NeZero (X.l i ^ M) := ⟨pow_ne_zero _ (X.lPrime i).out.ne_zero⟩
  have hP'e : ∀ q, ∃ v, Over (P q) v ∧ v ∈ ch := by
    intro q
    obtain ⟨v, hv⟩ := exists_isConjPl (P q)
    by_cases h : P q ∈ ch
    · exact ⟨_, over_refl _, h⟩
    · exact ⟨v, Or.inr hv, not_not.1 (mt (hch _ _ hv (ne_of_isSplitPl (hA.1 q _ (over_refl _)).1 hv)).2 h)⟩
  choose P' hP' hP'c using hP'e
  choose σ hσ using fun q => exists_isFrob (F := D.host.E) (N.plOm.2 (P' q))
  let J₁ : Finset (Fin R ⊕ Fin R) := Finset.univ.map Function.Embedding.inl
  let J₂ : Finset (Fin R ⊕ Fin R) := Finset.univ.map Function.Embedding.inr
  have hQs : IsSub P (J₂ ∪ J₁) Q := fun v => by
    rw [hQ]
    exact exists_congr fun q => by rcases q with q | q <;> simp [J₁, J₂]
  obtain ⟨Q₁, hQ₁⟩ := exists_isSub P J₁
  obtain ⟨a1, a2, a3, -⟩ := hQs.admissible Y hd hA hAq hAd
  obtain ⟨b1, b2, b3, -⟩ := hQ₁.admissible Y hd hA hAq hAd
  obtain ⟨mQ, hmQ⟩ := exists_coord (A := F.A j b) (e := e) (x := x) hABle P Q M
    fun a => hx M _ a1.1 a2 a1.2.1 a (a3.mono_right (hlev a))
  obtain ⟨m₁, hm₁⟩ := exists_coord (A := F.A j b) (e := e) (x := x) hABle P Q₁ M
    fun a => hx M _ b1.1 b2 b1.2.1 a (b3.mono_right (hlev a))
  choose ε hε hεu using fun a => exists_exponent hM (fun q => (hA.2.2 q).2.1) hS sg a (hP' (.inr a)) (hσ (.inr a))
  refine ⟨mQ.det, ⟨∏ a, (polyMat D.R.r (fun m => hcoef i (P' (.inr a)) m • t m (P' (.inr a))) MvPolynomial.C
    ((1 + MvPolynomial.X (.inl a)) ^ ε a)).det, m₁.det, ?_, ?_, ?_⟩, ?_⟩
  · refine mem_span_of_aeval_eq_zero (X.Ok_inj i M) (NeZero.pos _) (X.zk_prim i M) _ fun u hu hu' => ?_
    obtain ⟨χ, hχ⟩ := exists_isChi P Q u hu
    obtain ⟨χ₁, hχ₁⟩ := exists_isChi P Q₁ u hu
    have := det_factor hrel' hbs hABle ht hAc (hx M) hd hA hAq hAd hlev hP' hP'c hσ hu (J₀ := J₁)
      (by rintro (q | q) h; exacts [absurd (by simp [J₁]) h, hu' q]) hQ₁ hχ₁ (hm₁ M u χ₁ hχ₁) J₂
      (by simp [J₁, J₂, Finset.disjoint_left]) Q χ _ (by convert hQs) hχ (hmQ M u χ hχ)
    rw [map_sub, map_mul, sub_eq_zero, AlgHom.map_det, AlgHom.map_det, map_prod]
    refine this.trans ?_
    congr 1
    rw [Finset.prod_map]
    refine Finset.prod_congr rfl fun a _ => ?_
    refine Eq.trans ?_ (map_det_polyMat _ _ _ _
      (MvPolynomial.aeval (R := X.O i) fun q => (u q : X.Ok i M) - 1).toRingHom).symm
    congr 2
    · ext r; simp
    · rw [Function.Embedding.inr_apply, hεu a _ u hu hu']; simp
  · obtain ⟨χ₁, hχ₁⟩ := exists_isChi (n := X.l i ^ M) P Q₁ (1 : Fin R ⊕ Fin R → (X.Ok i 0)ˣ) (by simp)
    have := det_factor hrel' hbs hABle ht hAc (hx M) hd hA hAq hAd hlev hP' hP'c hσ (k := 0) (u := 1) (by simp)
      (J₀ := ∅) (fun _ _ => rfl) (Q₀ := ∅) (fun v => by simp) (χ₀ := 1) (fun x => by simp) (hco₀ M 0 1) J₁ (by simp)
      Q₁ χ₁ _ (fun v => by rw [hQ₁]; simp) hχ₁ (hm₁ 0 1 χ₁ hχ₁)
    have e1 : m₁.det.coeff 0 = (∏ q ∈ J₁, (polyMat D.R.r (fun m => hcoef i (P' q) m • t m (P' q))
        (RingHom.id _) 1).det) * m₀.det := by
      apply X.Ok_inj i 0
      rw [← aeval_one_sub_one, AlgHom.map_det, map_mul, map_prod, RingHom.map_det]
      refine this.trans ?_
      congr 1
      refine Finset.prod_congr rfl fun q _ => ?_
      rw [map_det_polyMat]
      congr 2
      cases sg <;> simp [sgnProd]
    have hu : IsUnit (∏ q ∈ J₁, (polyMat D.R.r (fun m => hcoef i (P' q) m • t m (P' q)) (RingHom.id _) 1).det) := by
      refine IsUnit.prod_iff.2 fun q hq => ?_
      obtain ⟨a, -, rfl⟩ := Finset.mem_map.1 hq
      have hv := hA.1 (.inl a) _ (hP' (.inl a))
      have hidx : ∀ m ∈ Finset.Icc 1 D.R.r, HkIdx i m (P' (.inl a)) := fun m hm =>
        ⟨(Finset.mem_Icc.1 hm).1, (Finset.mem_Icc.1 hm).2, hv.1, hv.2.2.2.1⟩
      have := X.resO_ac i
      have h1 := isUnit_det_of_eigen hbs (HkIdx i) (hkO Y i j b) t
        (fun k p k' p' hg hg' => LinearMap.ext fun w => LinearMap.congr_fun ((hH i hW).1 j b k p k' p' hg hg') w)
        ht (Finset.Icc 1 D.R.r) (P' (.inl a)) (hcoef i (P' (.inl a))) hidx (by
          rw [hB]
          intro w hw hw' ev hev
          obtain ⟨s, -, -, hs⟩ := hT3 w hw hw' ev hev
          have h2 := hHu _ _ (hP' (.inl a)) hv.1 hv.2.2.2.1 (hS.1 a) s
          rw [← IsLocalRing.residue_ne_zero_iff_isUnit] at h2 ⊢
          convert h2 using 1
          simp only [map_add, map_sum, map_mul]
          congr 1
          refine Finset.sum_congr rfl fun m hm => ?_
          have h3 := (IsLocalRing.residue_eq_zero_iff _).2 (hs m _ (hidx m hm))
          rw [map_sub, sub_eq_zero] at h3
          rw [h3, hcoef, map_mul])
      simpa [polyMat] using h1
    rw [e1, IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_eq_zero_iff.2 hu, zero_add,
      ENat.natCast_toNat (mt IsDiscreteValuationRing.addVal_eq_top_iff.1 hd₀)]
  · obtain ⟨w, ν, hw, hν, hdet⟩ := residue_prod_det D.R.r
      (fun a m => hcoef i (P' (.inr a)) m • t m (P' (.inr a))) (IsLocalRing.residue (X.O i)) ε hε Sum.inl
    exact ⟨w, ν, hw, hν, by rw [hdet, sub_self]; exact Ideal.zero_mem _⟩
  · intro k u χ hu hχ hne T hT hw
    have hχ' : IsChi P Q u χ := fun y => by
      rw [hχ]
      exact Finset.prod_congr rfl fun q _ => by rw [dif_pos]
    have : Module.Finite (X.O i) (X.Ok i k) := X.Ok_fin i k
    have : FaithfulSMul (X.O i) (X.Ok i k) := (faithfulSMul_iff_algebraMap_injective _ _).2 (X.Ok_inj i k)
    have : IsLocalHom (algebraMap (X.O i) (X.Ok i k)) := Algebra.IsIntegral.isLocalHom _ _
    have hV : IsLatIn (Submodule.span (X.O i) (Set.range bs))
        ((Submodule.span (FractionRing (X.O i)) (F.B j b : Set (Y.Fm i j b))).restrictScalars (X.O i)) := by
      rw [hB]
      refine ⟨hlat.1, fun v hv => Submodule.subset_span hv, fun v hv => hlat.2.2 v ?_⟩
      exact (Submodule.span_le (R := FractionRing (X.O i))).2 (fun y hy => hlat.2.1 hy) hv
    rw [AlgHom.map_det] at hne ⊢
    have h1 := sIdx_le_of_coords (X.Ok_inj i k) (X.l i) hx0 hbs hV (th := th)
      (fun a => by
        rw [Submodule.restrictScalars_mem, ← hsp]
        exact Submodule.subset_span ⟨e a, he a, rfl⟩) hm₀ hd₀ (hmQ k u χ hχ') hne hT fun a => hw _ (he a)
    rw [hB, hthr] at h1
    exact h1
end GlobalTheory.TwistDet
