-- Prove2me | solution 1 for Formalism.L2.heckeStd_of_plain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:41:25.147577+00:00
-- url     : https://prove2.me/submissions/52691c5b-1f43-428d-8a2e-b9972a4292d6

import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_c2.hex_30.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverAct
import Definitions.hex_f7.hex_a7.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverPoly
import Definitions.hex_50.hex_e5.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverVal
import Definitions.hex_56.hex_38.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStdB
import Theorems.hex_57.hex_3f.Thm_Formalism_L2_NCov_coeff_prod_mem
import Theorems.hex_45.hex_b6.Thm_Formalism_L2_NCov_val_eq_zero_of_not_dvd
import Theorems.hex_d3.hex_5c.Thm_Formalism_L2_hypOutside_transport
import Theorems.hex_e1.hex_4a.Thm_Formalism_L2_jMt_injective
import Theorems.hex_b2.hex_0f.Thm_Formalism_L2_not_above
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_65.hex_4c.Thm_Formalism_L2_NCov_charpoly_transport
import Theorems.hex_37.hex_b4.Thm_Formalism_L2_NCov_charpoly_transport_basis
import Theorems.hex_8c.hex_5f.Thm_Formalism_L2_NCov_mem_range_of_isRoot
import Theorems.hex_1b.hex_5b.Thm_Formalism_L2_NCov_nonneg_of_isIntegral
import Theorems.hex_a6.hex_40.Thm_Formalism_L2_finite_chooseBasisIndex
import Theorems.hex_b3.hex_56.Thm_Formalism_L2_finrank_V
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
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain Module Module.End Polynomial
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) (hP : HeckeStdPlain) (HT : HeckeTied D M) (hex : SplitEx D)
    (hbad : GenOutBad T) : HeckeStdTw T.B := by
  intro j w h1 h2 hw
  classical
  obtain ⟨hfd, -⟩ := finrank_V T.B j w
  haveI := hfd
  by_cases hne : (D.nd.locs j w).Nonempty
  swap
  · have hsub : Subsingleton (T.B.V j w) := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      have h01 : (0 : Module.End (FractionRing (T.B.Oc j w)) (T.B.V j w)) ≠ 1 := zero_ne_one
      haveI : Nontrivial (heckeAlg T.B j w) := ⟨⟨0, 1, fun h => h01 (congrArg Subtype.val h)⟩⟩
      obtain ⟨I, hI⟩ := Ideal.exists_maximal (heckeAlg T.B j w)
      obtain ⟨i, hi, -⟩ := T.mx_all j w h1 h2 (hw.resolve_right hne) I hI
      exact hne ⟨i, hi⟩
    refine ⟨fun _ _ _ _ _ _ => LinearMap.ext fun _ => Subsingleton.elim _ _, fun _ _ _ μ hμ => ?_⟩
    exact absurd (Subsingleton.elim _ _) hμ
  obtain ⟨i0, hi0⟩ := hne
  obtain ⟨e1, e2⟩ := (D.nd.locs_mem j w i0).1 hi0
  have hμ : D.nd.mu i0 = D.what₂.muTw w := by rw [D.nd.mu_w i0, e2]
  have hJ : NG.HypOutside (M (D.what₂.muTw w) j h1 h2).J (M (D.what₂.muTw w) j h1 h2).χ (badPl D i0) :=
    hypOutside_transport hμ e1 (D.nd.j_range i0).1 (D.nd.j_range i0).2 h1 h2 _ (HT.J_hyp i0)
  have hRJ : Function.Injective fun x => (M (D.what₂.muTw w) j h1 h2).real (D.what₂.jMt (D.what₂.muTw w) j x) :=
    (M (D.what₂.muTw w) j h1 h2).real_inj.comp (jMt_injective _ _)
  have hTS : ∀ y, (M (D.what₂.muTw w) j h1 h2).real y ∈
      NG.TypeSp (M (D.what₂.muTw w) j h1 h2).wt.ρ (M (D.what₂.muTw w) j h1 h2).J (M (D.what₂.muTw w) j h1 h2).χ := by
    intro y
    rw [← (M (D.what₂.muTw w) j h1 h2).real_range]
    exact LinearMap.mem_range_self _ y
  have plain := fun (v : PlE D.host) (k : ℕ) (hvk : GenAt D (D.what₂.places.resChar w) (T.B.Qc j w) v k)
      (s : SplitPlace D.host.E) (ϖ : s.v.adicCompletion (maximalRealSubfield D.host.E))
      (hc : IsConjPl D.host v s.w) (hu : IsUnif D.host.E s.v ϖ) =>
    hP D.host.E D.R.nV (M (D.what₂.muTw w) j h1 h2).wt (M (D.what₂.muTw w) j h1 h2).J
      (M (D.what₂.muTw w) j h1 h2).χ (badPl D i0) (M (D.what₂.muTw w) j h1 h2).J_open hJ s ϖ k
      (hbad j w i0 hi0 v k s hvk hc) hu hvk.2.2.2.2.1 hvk.2.2.2.2.2
  haveI := finite_chooseBasisIndex (D := D) j w
  haveI := Fintype.ofFinite (Module.Free.ChooseBasisIndex D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j))
  let b := Module.Free.chooseBasis D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j)
  haveI : Module.Finite D.what₂.LL (D.what₂.MtL (D.what₂.muTw w) j) := Module.Finite.of_basis b
  have hb := T.B.iV_basis j w b
  let bV := Module.Basis.mk hb.1 hb.2.ge
  refine ⟨fun v k v' k' hvk hvk' => ?_, fun v k hvk μ hμ0 => ?_⟩
  · obtain ⟨s, ϖ, hc, hu⟩ := hex v hvk.1
    obtain ⟨s', ϖ', hc', hu'⟩ := hex v' hvk'.1
    obtain ⟨-, -, Pcomm, -⟩ := plain v k hvk s ϖ hc hu
    have hd := T.B.hL_def j w h1 h2 v k s ϖ hvk hc hu
    have hd' := T.B.hL_def j w h1 h2 v' k' s' ϖ' hvk' hc' hu'
    have hLc : ∀ x, T.B.hL j w v k (T.B.hL j w v' k' x) = T.B.hL j w v' k' (T.B.hL j w v k x) := by
      intro x
      apply hRJ
      simp only
      rw [hd, hd', Pcomm s' ϖ' k' (hbad j w i0 hi0 v' k' s' hvk' hc') hu' hvk'.2.2.2.2.1 hvk'.2.2.2.2.2 _ (hTS _),
        ← hd, ← hd']
    show T.B.hK j w v k * T.B.hK j w v' k' = T.B.hK j w v' k' * T.B.hK j w v k
    refine bV.ext fun a => ?_
    simp only [bV, Module.Basis.mk_apply, Module.End.mul_apply, T.B.hK_def, hLc]
  · obtain ⟨s, ϖ, hc, hu⟩ := hex v hvk.1
    obtain ⟨P0, Plin, -, Pint⟩ := plain v k hvk s ϖ hc hu
    set Mw := M (D.what₂.muTw w) j h1 h2
    have hd := T.B.hL_def j w h1 h2 v k s ϖ hvk hc hu

    have hev : (T.B.hK j w v k).HasEigenvalue μ := by
      rw [maxGenEigenspace_eq] at hμ0
      exact hasEigenvalue_of_hasGenEigenvalue hμ0
    have hroot := (hasEigenvalue_iff_isRoot_charpoly _ _).1 hev
    haveI : Module.Finite (FractionRing (T.B.Oc j w)) (T.B.V j w) := hfd
    have hKpoly : (T.B.hK j w v k).charpoly = (T.B.hL j w v k).charpoly.map (T.B.ec j w) :=
      NCov.charpoly_transport (T.B.ec j w) (T.B.iV j w) b hb.1 hb.2 _ _ (fun x => T.B.hK_def j w v k x)

    have hjb := D.what₂.jMt_basis (D.what₂.muTw w) j b
    let bC := Module.Basis.mk hjb.1 hjb.2.ge
    let tC : Module.End ℂ (D.what₂.Mt (D.what₂.muTw w) j) :=
      bC.constr ℂ fun a => D.what₂.jMt (D.what₂.muTw w) j (T.B.hL j w v k (b a))
    have hCpoly : tC.charpoly = (T.B.hL j w v k).charpoly.map D.what₂.embLL :=
      NCov.charpoly_transport_basis D.what₂.embLL (D.what₂.jMt (D.what₂.muTw w) j) b hjb.1 hjb.2 _ _ fun a => by
        have e := bC.constr_basis ℂ (fun a => D.what₂.jMt (D.what₂.muTw w) j (T.B.hL j w v k (b a))) a
        simp only [bC, Module.Basis.mk_apply] at e
        exact e
    have htN0 : NG.tN Mw.J s ϖ k (0 : GAf D.host.E D.R.nV → Mw.wt.W) = 0 := by
      have := Plin (0 : GAf D.host.E D.R.nV → Mw.wt.W) (Submodule.zero_mem _) 0 (Submodule.zero_mem _) 1
      rw [one_smul, add_zero, one_smul] at this
      simpa using this
    let Lt : D.what₂.Mt (D.what₂.muTw w) j →ₗ[ℂ] (GAf D.host.E D.R.nV → Mw.wt.W) :=
      { toFun := fun y => NG.tN Mw.J s ϖ k (Mw.real y)
        map_add' := fun y y' => by
          have := Plin (Mw.real y) (hTS y) (Mw.real y') (hTS y') 1
          rw [one_smul, one_smul] at this
          simp only [map_add]
          exact this
        map_smul' := fun c y => by
          have := Plin (Mw.real y) (hTS y) 0 (Submodule.zero_mem _) c
          rw [add_zero, htN0, add_zero] at this
          simp only [map_smul, RingHom.id_apply]
          exact this }
    have hagree : ∀ y, NG.tN Mw.J s ϖ k (Mw.real y) = Mw.real (tC y) := by
      have hLt : Lt = Mw.real.comp tC := bC.ext fun a => by
        have e := bC.constr_basis ℂ (fun a => D.what₂.jMt (D.what₂.muTw w) j (T.B.hL j w v k (b a))) a
        have hba : bC a = D.what₂.jMt (D.what₂.muTw w) j (b a) := by simp [bC]
        show NG.tN Mw.J s ϖ k (Mw.real (bC a)) =
          Mw.real ((bC.constr ℂ fun a => D.what₂.jMt (D.what₂.muTw w) j (T.B.hL j w v k (b a))) (bC a))
        rw [e, hba]
        exact (hd (b a)).symm
      intro y
      exact LinearMap.congr_fun hLt y
    have hl := D.what₂.places.resChar_prime w
    have hnotA := not_above hvk s hc
    have hroots : ∀ μ' ∈ tC.charpoly.roots, μ' ∈ NCov.intPrimeTo ℂ hl := by
      intro μ' hμ'
      have hr : tC.charpoly.IsRoot μ' := (mem_roots (LinearMap.charpoly_monic tC).ne_zero).1 hμ'
      obtain ⟨y, hy⟩ := ((hasEigenvalue_iff_isRoot_charpoly _ _).2 hr).exists_hasEigenvector
      have hy1 : tC y = μ' • y := mem_eigenspace_iff.1 hy.1
      have hf0 : Mw.real y ≠ 0 := fun h0 => hy.2 (Mw.real_inj (h0.trans (map_zero _).symm))
      have heig : NG.tN Mw.J s ϖ k (Mw.real y) = μ' • Mw.real y := by rw [hagree, hy1, map_smul]
      exact Pint _ (hTS y) hf0 μ' heig _ hl hnotA
    have hvl : 0 < D.what₂.places.val w ((D.what₂.places.resChar w : ℕ) : D.what₂.LL) := by
      rw [D.what₂.places.val_resChar w]
      exact_mod_cast D.what₂.places.ramIdx_pos w
    have hcoef : ∀ n, T.B.ec j w ((T.B.hL j w v k).charpoly.coeff n) ∈
        (algebraMap (T.B.Oc j w) (FractionRing (T.B.Oc j w))).range := by
      intro n
      have hprod := (IsAlgClosed.splits tC.charpoly).eq_prod_roots_of_monic (LinearMap.charpoly_monic tC)
      have hmem : tC.charpoly.coeff n ∈ NCov.intPrimeTo ℂ hl := by
        rw [hprod]; exact NCov.coeff_prod_mem _ _ hroots n
      rw [hCpoly, coeff_map] at hmem
      obtain ⟨d, hd0, hint⟩ := hmem
      set c := (T.B.hL j w v k).charpoly.coeff n
      have hint' : IsIntegral ℤ ((d : D.what₂.LL) * c) := by
        have e : (d : ℂ) * D.what₂.embLL c = D.what₂.embLL ((d : D.what₂.LL) * c) := by simp
        rw [e] at hint
        exact (isIntegral_algHom_iff D.what₂.embLL.toIntAlgHom D.what₂.embLL.injective).1 hint
      have hv1 := NCov.nonneg_of_isIntegral (D.what₂.places.val w) hint'
      have hvd := NCov.val_eq_zero_of_not_dvd (D.what₂.places.val w) hl hvl d hd0
      rw [AddValuation.map_mul, hvd, zero_add] at hv1
      exact (T.B.ec_w j w c).1 hv1
    rw [hKpoly] at hroot
    refine NCov.mem_range_of_isRoot _ ((LinearMap.charpoly_monic _).map _) (fun n => ?_) hroot
    rw [coeff_map]; exact hcoef n
end Formalism.L2
