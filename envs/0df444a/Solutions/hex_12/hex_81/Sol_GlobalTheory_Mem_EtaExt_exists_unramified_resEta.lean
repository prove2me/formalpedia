-- Prove2me | solution 1 for GlobalTheory.Mem.EtaExt.exists_unramified_resEta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T06:27:18.781372+00:00
-- url     : https://prove2.me/submissions/124502d7-b144-4577-806d-e4037661443f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_b0.hex_62.Def_Formalism_LocalToGlobal_UnitaryNorms_CharTied
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_2a.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryCharOfOpenSubgroupAndHom
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_87.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdUnifMulUnitIdl
import Definitions.hex_4f.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfTameLoc
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_ad.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitOfRoot
import Definitions.hex_58.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnramifiedResEta
import Theorems.hex_de.hex_9b.Thm_GlobalTheory_Mem_EtaExt_freeHom_apply
import Theorems.hex_20.hex_24.Thm_GlobalTheory_Mem_EtaExt_freeHom_single
import Theorems.hex_93.hex_d7.Thm_GlobalTheory_Mem_EtaExt_freeHom_eq_finprod
import Theorems.hex_a7.hex_a2.Thm_GlobalTheory_Mem_EtaExt_valAt_diag
import Theorems.hex_2a.hex_49.Thm_GlobalTheory_Mem_EtaExt_valAt_locF
import Theorems.hex_ed.hex_f6.Thm_GlobalTheory_Mem_EtaExt_valAt_free
import Theorems.hex_c3.hex_d7.Thm_GlobalTheory_Mem_EtaExt_comap_bijective
import Theorems.hex_68.hex_0b.Thm_GlobalTheory_Mem_EtaExt_etaInf_eq
import Theorems.hex_37.hex_c5.Thm_GlobalTheory_Mem_EtaExt_etaFin_unif_zpow
import Theorems.hex_ba.hex_12.Thm_GlobalTheory_Mem_EtaExt_compat
import Theorems.hex_e2.hex_cc.Thm_GlobalTheory_Mem_EtaExt_infIdele_mem
import Theorems.hex_50.hex_e1.Thm_GlobalTheory_Mem_EtaExt_infDiag_eq
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c2.hex_30.Thm_Formalism_L2_Host_Frame_iso_coe
import Theorems.hex_a2.hex_55.Thm_Formalism_L2_Host_HChar_resFin_apply
import Theorems.hex_fe.hex_0a.Thm_Formalism_L2_Host_HChar_resInf_apply
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_86.hex_15.Thm_GlobalTheory_Mem_Chr_IdlFact_valAt_localIdele_ne
import Theorems.hex_4d.hex_b2.Thm_GlobalTheory_Mem_Chr_IdlFact_valAt_localIdele_self
import Theorems.hex_30.hex_d7.Thm_GlobalTheory_Mem_UnitOpen_unit_open_and_congr_open
import Theorems.hex_e0.hex_0b.Thm_GlobalTheory_ModelChar_exists_modelChar
import Theorems.hex_ce.hex_a0.Thm_GlobalTheory_exists_unitary_char_of_open_subgroup_and_hom
import Theorems.hex_3e.hex_4e.Thm_ReciprocityTheory_Neutral_Bridge_HCFR_infIdele_mem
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
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.EtaExt
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
open Classical
namespace GlobalTheory.Mem.EtaExt
theorem _root_.solution : ∀ (F L : Type) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L] (c : L ≃ₐ[F] L) (I : Type) [Fintype I] (φ : I → L →+* ℂ), CMData F c φ → (∀ (P : HeightOneSpectrum (𝓞 L)) (k : Fˣ), ordF P (upF F k) = ordF (P.under (𝓞 F)) k) → (∀ a : Fˣ, (∏ᶠ v : HeightOneSpectrum (𝓞 F), etaFin (L := L) F v a) * ∏ w : InfinitePlace F, etaInf F w a = 1) → ∀ (n : I → ℤ), (∀ i, Odd (n i)) → (∀ ζ : L, (∃ m : ℕ, 0 < m ∧ ζ ^ m = 1) → ∃ δ : Lˣ, (δ : L) = ζ * c (δ : L) ∧ (∀ P : HeightOneSpectrum (𝓞 L), (aboveF (L := L) F (P.under (𝓞 F))).card = 1 → Even (ordF P δ)) ∧ ∏ i, (φ i (δ : L) / ((‖φ i (δ : L)‖ : ℝ) : ℂ)) ^ n i = 1) → ∃ χ : HChar L, χ.IsUnitary ∧ (∀ v, χ.UnrAt v) ∧ χ.ResEta F ∧ χ.HasInf φ n := by
  intro F L _ _ _ _ _ c I _ φ h hord hprod n hn hroot
  have := h.real
  obtain ⟨ψ, hψc, hψu, hψi, -, hψl, hψd⟩ := GlobalTheory.ModelChar.exists_modelChar L I φ h.bij n ∅ (fun _ => 1) (by simp)
  have hψl' : ∀ v x, ψ (localIdele L v x) = 1 := fun v x => hψl v (by simp) x
  have hψF : ∀ v k, ψ (locF F v k) = 1 := fun v k => by
    unfold locF
    rw [map_prod]
    exact Finset.prod_eq_one fun Q _ => hψl' _ _
  have hψinf : ∀ k : Lˣ, ((ψ (infDiag k) : ℂˣ) : ℂ) = ∏ i, (φ i (k : L) / ((‖φ i (k : L)‖ : ℝ) : ℂ)) ^ n i := fun k => by
    rw [infDiag_eq, map_prod, Units.coe_prod]
    symm
    exact Fintype.prod_bijective _ h.bij _ _ fun i => (hψi i k).symm
  let β := freeHom fun v => locF (L := L) F v (unif v)
  let b := freeHom fun v => etaFin (L := L) F v (unif v)
  have hψβ : ∀ m, ψ (β m) = 1 := fun m => by
    show ψ (freeHom _ (Multiplicative.ofAdd (Multiplicative.toAdd m))) = 1
    rw [freeHom_apply, map_prod]
    exact Finset.prod_eq_one fun v _ => by rw [map_zpow, hψF, one_zpow]
  obtain ⟨χ, hχc, hχu, hχU, hχA⟩ := GlobalTheory.exists_unitary_char_of_open_subgroup_and_hom (Ideles L)
    (Lˣ × Multiplicative (HeightOneSpectrum (𝓞 F) →₀ ℤ)) (unitIdl L)
    (GlobalTheory.Mem.UnitOpen.unit_open_and_congr_open L).1 ((diagUnits L).coprod β) (MonoidHom.coprod 1 b) ψ hψc hψu
    (fun y => by
      show ‖((1 * freeHom _ (Multiplicative.ofAdd (Multiplicative.toAdd y.2)) : ℂˣ) : ℂ)‖ = 1
      rw [one_mul, freeHom_apply, Units.coe_prod, norm_prod]
      refine Finset.prod_eq_one fun v _ => ?_
      unfold etaFin
      split_ifs <;> simp)
    (fun y hy => by
      obtain ⟨k, m⟩ := y
      show 1 * freeHom _ (Multiplicative.ofAdd (Multiplicative.toAdd m)) = ψ (diagUnits L k * β m)
      rw [one_mul, map_mul, hψβ, mul_one, hψd, Finset.prod_empty, mul_one, freeHom_eq_finprod]
      apply Units.ext
      rw [hψinf]
      refine compat h hord hprod hn hroot k _ fun P => ?_
      have h1 : valAt P (diagUnits L k * freeHom _ (Multiplicative.ofAdd (Multiplicative.toAdd m))) = 1 := hy P
      rw [map_mul, valAt_diag, valAt_free hord, ← WithZero.exp_add, ← WithZero.exp_zero, WithZero.exp_inj] at h1
      omega)
  have hχd : ∀ k : Lˣ, χ (diagUnits L k) = 1 := fun k => by simpa using hχA (k, 1)
  have hχβ : ∀ m, χ (β m) = b m := fun m => by simpa using hχA (1, m)
  refine ⟨⟨χ, hχc, hχd⟩, hχu, fun v x hx => ?_, ⟨fun v k => ?_, fun w k => ?_⟩, fun k => ?_⟩
  · show χ (localIdele L v x) = 1
    rw [hχU _ fun w => ?_, hψl']
    show valAt w _ = 1
    by_cases e : w = v
    · subst e; rw [valAt_localIdele_self]; exact hx
    · exact valAt_localIdele_ne e x
  · have e : HChar.resFin ⟨χ, hχc, hχd⟩ v k = χ (locF F v k) := by
      rw [HChar.resFin_apply]
      unfold locF
      rw [map_prod]
      rfl
    have h1 := hχβ (Multiplicative.ofAdd (Finsupp.single v (ordF v k)))
    have h2 := hχU (locF F v k * (β (Multiplicative.ofAdd (Finsupp.single v (ordF v k))))⁻¹) fun P => by
      show valAt P _ = 1
      rw [map_mul, map_inv, valAt_locF hord, valAt_free hord, Finsupp.single_apply]
      simp only [eq_comm (a := v)]
      exact mul_inv_cancel₀ WithZero.exp_ne_zero
    rw [map_mul, map_mul, map_inv, map_inv, hψF, hψβ, inv_one, mul_one, mul_inv_eq_one, h1] at h2
    rw [e, h2, freeHom_single, etaFin_unif_zpow]
  · obtain ⟨i, rfl⟩ := ((comap_bijective h).comp h.bij).2 w
    have e : aboveInf (L := L) F ((InfinitePlace.mk (φ i)).comap (algebraMap F L)) = {InfinitePlace.mk (φ i)} := by
      ext w'
      simp only [aboveInf, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact (comap_bijective h).1.eq_iff
    show HChar.resInf _ ((InfinitePlace.mk (φ i)).comap (algebraMap F L)) k =
      etaInf F ((InfinitePlace.mk (φ i)).comap (algebraMap F L)) k
    rw [HChar.resInf_apply, e, Finset.prod_singleton]
    apply Units.ext
    rw [etaInf_eq (φ i) (hn i), ← hψi, ← hχU _ (infIdele_mem _ _)]
    rfl
  · rw [← hψinf, ← hχU _ (by rw [infDiag_eq]; exact prod_mem fun w _ => infIdele_mem _ _)]
    rfl
end GlobalTheory.Mem.EtaExt
