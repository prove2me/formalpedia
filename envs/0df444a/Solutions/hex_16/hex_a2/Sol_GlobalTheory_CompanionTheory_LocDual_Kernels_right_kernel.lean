-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocDual.Kernels.right_kernel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:09:14.781412+00:00
-- url     : https://prove2.me/submissions/839f8a9a-29cb-4169-98a6-ac4bc31818ab

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_be.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_CupFlipContinuousCocycleStatement
import Definitions.hex_b9.hex_81.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsDualLatticesStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_b1.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_ExistsFinsetSep
import Theorems.hex_32.hex_4b.Thm_GlobalTheory_CompanionTheory_LocDual_Kernels_mem_of_forall_pow
import Theorems.hex_09.hex_ea.Thm_GlobalTheory_CompanionTheory_LocDual_Kernels_exists_finset_sep
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_c9.hex_8c.Thm_GlobalTheory_T_cup_flip_continuous_cocycle
import Theorems.hex_a2.hex_69.Thm_GlobalTheory_T_exists_dual_lattices
import Theorems.hex_b8.hex_6e.Thm_GlobalTheory_T_lattice_open_compact_nhds_basis
import Theorems.hex_8f.hex_b3.Thm_GlobalTheory_TateTop_Gen_congr
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_TateTop_Gen_step
import Theorems.hex_7b.hex_c9.Thm_GlobalTheory_TateTop_IsCoc_add
import Theorems.hex_25.hex_bb.Thm_GlobalTheory_TateTop_IsCoc_map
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocDual GlobalTheory.CompanionTheory.LocDual.Kernels
namespace GlobalTheory.CompanionTheory.LocDual.Kernels
theorem _root_.solution (D : D7) (l : ℕ) [Fact l.Prime] (K : FinExt l)
    (hD : DualD ((D.loc l).PD K)) (hC : CobLO ((D.loc l).PD K))
    (LL : Type) [Field LL] [Algebra ℚ_[l] LL] [TopologicalSpace LL] (O : Type) [CommRing O]
    [Algebra O LL] (hO : GoodO (Qp := ℚ_[l]) LL O) (A A' : GRep ↥(GK K) ℚ_[l] LL O)
    (P : A.V →ₗ[LL] A'.V →ₗ[LL] LL) (hP : IsDual1 ((D.loc l).PD K) A.ρ A'.ρ P)
    (b : ↥(GK K) → A'.V) (hb : b ∈ continuousCocycles A'.ρ)
    (hab : ∀ a ∈ continuousCocycles A.ρ, CobL ((D.loc l).PD K) (cupL A'.ρ P a b)) : b ∈ B1 A'.ρ := by
  classical
  obtain ⟨⟨hdom, hdvr, hfrac⟩, -⟩ := id hO
  haveI := hdom
  haveI := hdvr
  haveI := hfrac
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨LA, LA', hLat, -⟩ := (GlobalTheory.T.exists_dual_lattices D l K).2 LL O hO A A' P hP
  obtain ⟨-, hLat2⟩ := id hLat
  obtain ⟨L1, hL1⟩ := (GlobalTheory.T.exists_dual_lattices D l K).1 LL O hO
  have h52 := GlobalTheory.T.lattice_open_compact_nhds_basis D l K LL O hO A' LA' ϖ hϖ
  have h53 := GlobalTheory.T.cup_flip_continuous_cocycle D l K LL O hO A A' P hP
  have hb' : Continuous b ∧ ∀ g h, b (g * h) = b g + A'.ρ g (b h) := hb
  obtain ⟨β, hβdef⟩ : ∃ β : LL, β = algebraMap O LL ϖ := ⟨_, rfl⟩
  have hβ : β ≠ 0 := by
    rw [hβdef]
    exact fun h => hϖ.ne_zero (IsFractionRing.injective O LL (h.trans (map_zero _).symm))
  have hmkLC : IsLocallyConstant (Submodule.Quotient.mk (p := LA'.T)) := by
    refine (IsLocallyConstant.iff_exists_open _).2 fun x => ⟨(· + -x) ⁻¹' (LA'.T : Set A'.V),
      h52.1.preimage (continuous_add_const _), ?_, fun x' hx' => ?_⟩
    · simp
    · exact (Submodule.Quotient.eq _).2 (by simpa [sub_eq_add_neg] using hx')
  have hactD : ∀ g (v : A'.V), Formalism.WeaklyAdmissibleFiltrations.actD LA' g (Submodule.Quotient.mk v) = Submodule.Quotient.mk (A'.ρ g v) :=
    fun g v => rfl
  have hlift : ∀ q : A'.V ⧸ LA'.T, Submodule.Quotient.mk (Formalism.MainNotions.N.liftD LA' q) = q := fun q => by
    unfold Formalism.MainNotions.N.liftD
    generalize_proofs hq
    exact hq.choose_spec
  have e1 : ∀ (v : A'.V) g, (LinearMap.pi fun g => Formalism.WeaklyAdmissibleFiltrations.actD LA' g - LinearMap.id)
      (Submodule.Quotient.mk v : A'.V ⧸ LA'.T) g = Submodule.Quotient.mk (A'.ρ g v - v) := fun v g => by
    simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply, hactD, Submodule.Quotient.mk_sub]
  have hBZ : BD LA' ≤ divisibleCocycles LA' := by
    intro s hs
    obtain ⟨z, rfl⟩ := LinearMap.mem_range.1 hs
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    show IsLocallyConstant _ ∧ ∀ g h, _ = _ + Formalism.WeaklyAdmissibleFiltrations.actD LA' g _
    refine ⟨?_, fun g h => ?_⟩
    · have hf : (fun g => (LinearMap.pi fun g => Formalism.WeaklyAdmissibleFiltrations.actD LA' g - LinearMap.id)
          (Submodule.Quotient.mk v : A'.V ⧸ LA'.T) g) =
          (Submodule.Quotient.mk (p := LA'.T)) ∘ fun g => A'.ρ g v + -v := funext fun g => by
        rw [e1, sub_eq_add_neg]; rfl
      have hcont : Continuous fun g : ↥(GK K) => A'.ρ g v + -v := (A'.cont v).add continuous_const
      have hlc := hmkLC.comp_continuous hcont
      convert hlc using 1
    · rw [e1, e1, e1, hactD, ← Submodule.Quotient.mk_add]
      congr 1
      rw [map_mul, Module.End.mul_apply, map_sub]
      abel
  have step : ∀ n : ℕ, ∃ x : A'.V, ∀ g, (β ^ n)⁻¹ • b g - (A'.ρ g x - x) ∈ LA'.T := by
    intro n
    have hc : (fun g => (Submodule.Quotient.mk ((β ^ n)⁻¹ • b g) : A'.V ⧸ LA'.T)) ∈ divisibleCocycles LA' := by
      show IsLocallyConstant _ ∧ ∀ g h, _ = _ + Formalism.WeaklyAdmissibleFiltrations.actD LA' g _
      refine ⟨hmkLC.comp_continuous (hb'.1.const_smul _), fun g h => ?_⟩
      simp only
      rw [hactD, ← Submodule.Quotient.mk_add, hb'.2 g h, smul_add, map_smul]
    have hcS := hD LL O hO L1 hL1 A A' LA LA' P hLat (BD LA') le_rfl hBZ _ hc (by
      intro d hd _
      have hd1 : d ∈ continuousCocycles A.ρ := (Submodule.mem_inf.1 hd).1
      have hdT : ∀ g, d g ∈ LA.T := fun g => (Submodule.mem_pi.1 (Submodule.mem_inf.1 hd).2) g (Set.mem_univ g)
      have hcup := (hC LL O hO L1 hL1 _ (h53.2 d hd1 b hb).1).1 (hab d hd1) ((β ^ n)⁻¹)
      unfold Formalism.MainNotions.N.CobO at hcup ⊢
      convert hcup using 2
      rename_i x
      rw [Submodule.Quotient.eq, hL1]
      have hl := (Submodule.Quotient.eq LA'.T).1 (hlift (Submodule.Quotient.mk ((β ^ n)⁻¹ • b x.2)))
      obtain ⟨a, ha⟩ := (hLat2 _).1 (LA'.stable x.1 _ hl) (d x.1) (hdT x.1)
      refine ⟨a, ?_⟩
      rw [Algebra.linearMap_apply, ← ha]
      simp only [Formalism.MainNotions.N.cupLD, Formalism.MainNotions.N.cupL, Pi.smul_apply, smul_eq_mul, map_sub, map_smul])
    obtain ⟨z, hz⟩ := LinearMap.mem_range.1 hcS
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    refine ⟨x, fun g => ?_⟩
    have h1 := congr_fun hz g
    rw [e1] at h1
    have h2 := LA'.T.neg_mem ((Submodule.Quotient.eq LA'.T).1 h1)
    rwa [neg_sub] at h2
  obtain ⟨U, hU⟩ : ∃ U : Submodule LL (↥(GK K) → A'.V), U = Submodule.span LL {b} ⊔ B1 A'.ρ := ⟨_, rfl⟩
  haveI hB1fd : FiniteDimensional LL ↥(B1 A'.ρ) := LinearMap.finiteDimensional_range _
  haveI : FiniteDimensional LL ↥U := by
    rw [hU]
    exact Submodule.finiteDimensional_sup _ _
  obtain ⟨F, hF⟩ := exists_finset_sep (k := LL) U.subtype
  let Φ : A'.V →ₗ[O] (↥F → A'.V) := (LinearMap.pi fun f : ↥F => A'.ρ f - LinearMap.id).restrictScalars O
  let Λ : Submodule O (↥F → A'.V) := ⨆ f : ↥F, LA'.T.map (LinearMap.single O (fun _ : ↥F => A'.V) f)
  have hΛ : Λ.FG := Submodule.fg_iSup _ fun f => LA'.fg.map _
  have hw : (fun f : ↥F => b f) ∈ LinearMap.range Φ := by
    refine mem_of_forall_pow Λ (LinearMap.range Φ) hΛ ϖ hϖ.not_isUnit _ fun n => ?_
    obtain ⟨x, hx⟩ := step n
    refine ⟨Φ (β ^ n • x), LinearMap.mem_range_self _ _, fun f => (β ^ n)⁻¹ • b f - (A'.ρ f x - x), ?_, ?_⟩
    · rw [← Finset.univ_sum_single (fun f : ↥F => (β ^ n)⁻¹ • b f - (A'.ρ f x - x))]
      exact Submodule.sum_mem _ fun f _ => Submodule.mem_iSup_of_mem f ⟨_, hx f, rfl⟩
    · funext f
      have e2 : (ϖ ^ n) • ((β ^ n)⁻¹ • b f - (A'.ρ f x - x)) = b f - β ^ n • (A'.ρ f x - x) := by
        rw [← algebraMap_smul LL (ϖ ^ n), map_pow, ← hβdef, smul_sub, smul_inv_smul₀ (pow_ne_zero n hβ)]
      show b f = Φ (β ^ n • x) f + (ϖ ^ n) • ((β ^ n)⁻¹ • b f - (A'.ρ f x - x))
      rw [e2]
      simp only [Φ, LinearMap.restrictScalars_apply, LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply,
        map_smul, smul_sub]
      abel
  obtain ⟨x, hx⟩ := LinearMap.mem_range.1 hw
  have hu : b - Formalism.WeaklyAdmissibleFiltrations.cob A'.ρ x ∈ U := by
    rw [hU]
    exact Submodule.sub_mem _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self b))
      (Submodule.mem_sup_right (LinearMap.mem_range_self (Formalism.WeaklyAdmissibleFiltrations.cob A'.ρ) x))
  have hzero : b - Formalism.WeaklyAdmissibleFiltrations.cob A'.ρ x = 0 := hF ⟨_, hu⟩ fun g hg => by
    have h1 := congr_fun hx ⟨g, hg⟩
    simp only [Φ, LinearMap.restrictScalars_apply, LinearMap.pi_apply, LinearMap.sub_apply,
      LinearMap.id_apply] at h1
    simp only [Submodule.coe_subtype, Pi.sub_apply, Formalism.WeaklyAdmissibleFiltrations.cob, LinearMap.pi_apply, LinearMap.sub_apply,
      LinearMap.id_apply]
    rw [h1, sub_self]
  exact LinearMap.mem_range.2 ⟨x, (sub_eq_zero.1 hzero).symm⟩
end GlobalTheory.CompanionTheory.LocDual.Kernels
