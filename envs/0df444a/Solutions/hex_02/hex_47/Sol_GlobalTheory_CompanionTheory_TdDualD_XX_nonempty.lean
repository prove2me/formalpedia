-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TdDualD.XX_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:09:03.106692+00:00
-- url     : https://prove2.me/submissions/8dae24c2-a86e-4c0f-9f71-36de92d4ba8f

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d3.hex_f9.Def_Formalism_SharpRestriction_LevelLetterCocycles_ChainRows
import Definitions.hex_f9.hex_33.Def_Development_AutomorphicSpectrum_Definitions_NonGaloisLines_TopLine
import Definitions.hex_7a.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_GoodOAdicCompleteCompactBasisStatement
import Definitions.hex_fc.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_LatticeOpenCompactNhdsBasisStatement
import Definitions.hex_e7.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsAdicCompleteSpanAlgebraMapOfFreeFinite
import Definitions.hex_41.hex_13.Def_ReciprocityTheory_ClassFieldTheory_PadicCompatibleSequences_ExistsPadicIntOfCompatibleSeq
import Definitions.hex_13.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_NonGaloisProofs_DualDOfDualQ
import Theorems.hex_5f.hex_67.Thm_GlobalTheory_CompanionTheory_TdDualD_jr_surj
import Theorems.hex_52.hex_eb.Thm_GlobalTheory_CompanionTheory_TdDualD_jr_act
import Theorems.hex_44.hex_3a.Thm_GlobalTheory_CompanionTheory_TdDualD_mem_Z1Q_of_jr
import Theorems.hex_ae.hex_1c.Thm_GlobalTheory_CompanionTheory_TdDualD_cup_congr2
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module GlobalTheory.CompanionTheory.LocDual
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TdDualD
variable {G : Type} [Group G] [TopologicalSpace G]
    {LL O : Type} [Field LL] [CommRing O] [Algebra O LL]
    {V V' : Type} [AddCommGroup V] [Module LL V] [Module O V] [IsScalarTower O LL V]
    [AddCommGroup V'] [Module LL V'] [Module O V'] [IsScalarTower O LL V']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}
namespace GlobalTheory.CompanionTheory.TdDualD
theorem _root_.solution {Cob : (G × G → LL) → Prop}
    (hCob : ∀ z z' : G × G → LL, (∀ x, ∃ a : O, z x - z' x = algebraMap O LL a) → (Cob z ↔ Cob z'))
    {L : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ} {L' : Formalism.WeaklyAdmissibleFiltrations.Lattice (O := O) ρ'}
    {P : V →ₗ[LL] V' →ₗ[LL] LL}
    (hP : ∀ x ∈ L.T, ∀ y ∈ L'.T, ∃ a : O, P x y = algebraMap O LL a) {ϖ : O}
    (hϖ : algebraMap O LL ϖ ≠ 0) (r : ℕ)
    (hdual : ∀ S', BQ L' _ (Ip_stable L' ϖ r) ≤ S' → S' ≤ quotientCocycles L' _ (Ip_stable L' ϖ r) →
      ∀ c' ∈ quotientCocycles L' _ (Ip_stable L' ϖ r),
      (∀ c ∈ quotientCocycles L _ (Ip_stable L ϖ r), (∀ s ∈ S', Cob (cupQ L L' P ϖ r c s)) →
        Cob (cupQ L L' P ϖ r c c')) → c' ∈ S')
    {S : Submodule O (G → V' ⧸ L'.T)} (hBS : BD L' ≤ S) (hSZ : S ≤ divisibleCocycles L')
    {c : G → V' ⧸ L'.T} (hc : c ∈ divisibleCocycles L') (hcS : c ∉ S) (hck : ∀ h, ϖ ^ r • c h = 0) :
    (XX Cob L L' P ϖ S c r).Nonempty := by
  let J : (G → ↥L'.T ⧸ Ip L' ϖ r) →ₗ[O] (G → V' ⧸ L'.T) := (jr L' hϖ r).compLeft G
  have hJ : ∀ b g, J b g = jr L' hϖ r (b g) := fun _ _ => rfl
  have hB : BQ L' _ (Ip_stable L' ϖ r) ≤ S.comap J := by
    rintro b ⟨x, rfl⟩
    refine hBS ⟨jr L' hϖ r x, ?_⟩
    funext g
    simp only [LinearMap.pi_apply, LinearMap.sub_apply, LinearMap.id_apply, hJ, map_sub, jr_act]
  have hZ : S.comap J ≤ quotientCocycles L' _ (Ip_stable L' ϖ r) :=
    fun b hb => mem_Z1Q_of_jr L' hϖ r b (hSZ hb)
  choose c' hc' using fun h => jr_surj L' hϖ r (c h) (hck h)
  have hJc : J c' = c := funext hc'
  have hc'Z : c' ∈ quotientCocycles L' _ (Ip_stable L' ϖ r) :=
    mem_Z1Q_of_jr L' hϖ r c' (by
      have : (fun g => jr L' hϖ r (c' g)) = c := funext hc'
      rw [this]; exact hc)
  by_contra hne
  apply hcS
  rw [← hJc]
  refine hdual (S.comap J) hB hZ c' hc'Z (fun d hd hs => ?_)
  by_contra hnot
  refine hne ⟨d, hd, fun s hsS hsk => ?_, fun hcob => hnot ?_⟩
  · choose s' hs' using fun h => jr_surj L' hϖ r (s h) (hsk h)
    have hJs : J s' = s := funext hs'
    have h1 := hs s' (by rw [Submodule.mem_comap, hJs]; exact hsS)
    have h2 := (hCob _ _ (cup_congr2 hP hϖ d s')).1 h1
    have h3 : (fun g => jr L' hϖ r (s' g)) = s := funext hs'
    rwa [h3] at h2
  · refine (hCob _ _ (cup_congr2 hP hϖ d c')).2 ?_
    have h3 : (fun g => jr L' hϖ r (c' g)) = c := funext hc'
    rwa [h3]
end GlobalTheory.CompanionTheory.TdDualD
