-- Prove2me | solution 1 for UpperTheory.V.HV.psiBar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:20:32.352482+00:00
-- url     : https://prove2.me/submissions/49b731bf-e0e4-47bc-af00-2d5c32b21111

import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
import Definitions.hex_bd.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PartOrd
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
import Definitions.hex_ce.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompOrd
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PsiBar
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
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
import Theorems.hex_ca.hex_0c.Thm_UpperTheory_Top_VVle_mono
import Theorems.hex_77.hex_1f.Thm_UpperTheory_V_BShape_mono
import Theorems.hex_d3.hex_6f.Thm_UpperTheory_V_Chr_SumLe_mono
import Theorems.hex_9f.hex_e8.Thm_UpperTheory_V_Chr_clsFacts
import Theorems.hex_f5.hex_08.Thm_UpperTheory_V_Chr_clsOnto
import Theorems.hex_e6.hex_5f.Thm_UpperTheory_V_HV_VLe_mono
import Theorems.hex_25.hex_eb.Thm_UpperTheory_V_HV_compAlg
import Theorems.hex_dd.hex_1b.Thm_UpperTheory_V_HV_compOrd
import Theorems.hex_55.hex_73.Thm_UpperTheory_V_HV_congrFacts
import Theorems.hex_bf.hex_8a.Thm_UpperTheory_V_HV_dirichletPrimeToLPart_mul_lPowerPart
import Theorems.hex_05.hex_86.Thm_UpperTheory_V_HV_omT
import Theorems.hex_11.hex_b7.Thm_UpperTheory_V_HV_partOrd
import Theorems.hex_14.hex_a3.Thm_UpperTheory_V_IsConjOm_cyc
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
import Theorems.hex_14.hex_35.Thm_UpperTheory_V_exists_isConjOm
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
attribute [local simp] GlobalTheory.CycInertial.coe_gen
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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


section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
private theorem cc_iff {Ω : Type} [Field Ω] [CharZero Ω] (σ : G ℚ Ω) : IsCC σ ↔ IsConjOm σ.toRingEquiv := Iff.rfl
private theorem dirHom_inj (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (O : Type) [CommRing O] (N : ℕ) [NeZero N] :
    Function.Injective (dirHom Ω O N) := by
  intro χ χ' h
  rw [← DirichletCharacter.toUnitHom_inj]
  ext u
  obtain ⟨σ, rfl⟩ := (Chr.clsOnto Ω N).1 u
  exact congrArg Units.val (DFunLike.congr_fun h σ)
private theorem ker_le (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O]
    [IsDomain O] {N : ℕ} [NeZero N] (ψ : DirichletCharacter O N) :
    (Chr.cls ℚ Ω l).ker ≤ (Chr.dirG ℚ Ω (comp l (th0 l ψ))).ker := by
  intro σ hσ
  rw [MonoidHom.mem_ker] at hσ ⊢
  have hl : l.Prime := Fact.out
  by_cases hlN : l ∣ N
  · have hpos : 0 < orderOf ψ := orderOf_pos ψ
    have hord : ¬ l ∣ orderOf (th0 l ψ) := (partOrd _ l hl ψ hpos).2.2.1
    have hord2 : ¬ l ∣ orderOf (comp l (th0 l ψ)) := fun h =>
      hord (dvd_trans h ((compAlg O N l hl).2.2.2.2.2.1 (th0 l ψ)).2.1)
    have hcond : (comp l (th0 l ψ)).conductor ∣ l := ((compOrd O N (th0 l ψ) l hl).2.2.1 hord2).2
    have hft : (comp l (th0 l ψ)).FactorsThrough l :=
      DirichletCharacter.FactorsThrough.mono _ (DirichletCharacter.factorsThrough_conductor _) hcond hlN
    have hk := (DirichletCharacter.factorsThrough_iff_ker_unitsMap hlN).1 hft
    have hmap : ZMod.unitsMap hlN (Chr.cls ℚ Ω N σ) = 1 := by
      have := DFunLike.congr_fun ((Chr.clsFacts ℚ Ω N).2.1 l hlN) σ
      rw [MonoidHom.comp_apply] at this
      rw [this, hσ]
    exact hk (MonoidHom.mem_ker.2 hmap)
  · have h1 : comp l (th0 l ψ) = 1 := ((compAlg O N l hl).2.2.2.2.2.1 (th0 l ψ)).2.2.1 hlN
    rw [h1]
    apply Units.ext
    show ((MulChar.toUnitHom (1 : DirichletCharacter O N)) (Chr.cls ℚ Ω N σ) : O) = 1
    rw [MulChar.coe_toUnitHom]
    simp
private theorem psi_cc (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] {O : Type} [CommRing O]
    [Algebra ℤ_[l] O] {N : ℕ} [NeZero N] (ψ : DirichletCharacter O N) (e : ℕ) {σ : G ℚ Ω} (h : IsConjOm σ.toRingEquiv) :
    Chr.Psi l e (Chr.dirG ℚ Ω ψ) σ = 1 ↔ PsiEven e ψ := by
  have hcyc : chiO ℚ Ω l O σ = -1 := by
    have h1 : cycZ ℚ Ω l σ = -1 := IsConjOm.cyc (E := ℚ) h
    simp only [chiO, MonoidHom.comp_apply, h1]
    ext
    simp
  have hcls : Chr.cls ℚ Ω N σ = -1 := (Chr.clsFacts ℚ Ω N).2.2.2.1 σ h
  have hinv : ((-1 : Oˣ) ^ e)⁻¹ = (-1) ^ e := by rw [← inv_pow, inv_neg_one]
  have hz : (chiO ℚ Ω l O ^ (e : ℤ)) σ = (-1) ^ e := by
    rw [zpow_natCast, MonoidHom.pow_apply, hcyc]
  simp only [Chr.Psi, MonoidHom.mul_apply, hz, Chr.dirG, MonoidHom.comp_apply, hcls, PsiEven]
  rw [mul_eq_one_iff_eq_inv', hinv, ← Units.val_inj, MulChar.coe_toUnitHom]
  simp
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
namespace UpperTheory.V.HV
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (w : G ℚ Ω →* c.Oˣ), IsOmT c w → ∀ (N : ℕ) [NeZero N] (ψ : DirichletCharacter c.O N),
      (∃ b < l - 1, Chr.dirG ℚ Ω (comp l (th0 l ψ)) = w ^ b ∧
        ∀ e : ℕ, Congr c (Chr.Psi l e (Chr.dirG ℚ Ω ψ)) (w ^ (e + b) * Chr.dirG ℚ Ω (chiP l ψ))) ∧
      (∀ e : ℕ, PsiEven e ψ ↔ ∀ σ : G ℚ Ω, IsCC σ → Chr.Psi l e (Chr.dirG ℚ Ω ψ) σ = 1) ∧
      orderOf (Chr.dirG ℚ Ω ψ) = orderOf ψ ∧
      ∀ ψ' : DirichletCharacter c.O N, Chr.dirG ℚ Ω (ψ * ψ') = Chr.dirG ℚ Ω ψ * Chr.dirG ℚ Ω ψ' ∧ (Chr.dirG ℚ Ω ψ = Chr.dirG ℚ Ω ψ' → ψ = ψ') := by
  intro Ω _ _ _ l _ c w hw N _ ψ
  have hl : l.Prime := Fact.out
  have cf := congrFacts Ω l c
  have hmul : ∀ a a' : DirichletCharacter c.O N,
      Chr.dirG ℚ Ω (a * a') = Chr.dirG ℚ Ω a * Chr.dirG ℚ Ω a' := fun a a' => map_mul (dirHom Ω c.O N) a a'
  have hpw : ∀ (a : DirichletCharacter c.O N) (n : ℕ),
      Chr.dirG ℚ Ω (a ^ n) = Chr.dirG ℚ Ω a ^ n := fun a n => map_pow (dirHom Ω c.O N) a n
  have hone : Chr.dirG ℚ Ω (1 : DirichletCharacter c.O N) = 1 := map_one (dirHom Ω c.O N)
  obtain ⟨_, hwc⟩ := hw
  have hfacts := (omT Ω l c).2 w ⟨‹_›, hwc⟩
  have hker : w.ker ≤ (Chr.dirG ℚ Ω (comp l (th0 l ψ))).ker := by
    rw [hfacts.2.1]; exact ker_le Ω l ψ
  obtain ⟨b, hb, hbeq⟩ := hfacts.2.2.2.2.2.2.2 _ hker
  refine ⟨⟨b, hb, hbeq, fun e => ?_⟩, ?_, orderOf_injective (dirHom Ω c.O N) (dirHom_inj Ω c.O N) ψ,
    fun ψ' => ⟨hmul ψ ψ', fun h => dirHom_inj Ω c.O N h⟩⟩
  · have hdec : ψ = comp l (th0 l ψ) * chiP l ψ * kap l ψ := by
      rw [chiP, mul_comm (th0 l ψ), mul_inv_cancel_left, dirichletPrimeToLPart_mul_lPowerPart]
    have hψ' : Chr.dirG ℚ Ω ψ = w ^ b * Chr.dirG ℚ Ω (chiP l ψ) * Chr.dirG ℚ Ω (kap l ψ) := by
      conv_lhs => rw [hdec]
      rw [hmul, hmul, hbeq]
    have hpos : 0 < orderOf ψ := orderOf_pos ψ
    have hkord := (partOrd _ l hl ψ hpos).1
    have hkap : Congr c (Chr.dirG ℚ Ω (kap l ψ)) 1 := by
      apply cf.2.2.1 _ ((orderOf ψ).factorization l)
      rw [← hpw, show kap l ψ = lPart l ψ from rfl, ← hkord, pow_orderOf_eq_one, hone]
    have hcw : Congr c (chiO ℚ Ω l c.O) w := cf.1.symm hwc
    have hpowc : ∀ n : ℕ, Congr c (chiO ℚ Ω l c.O ^ n) (w ^ n) := by
      intro n
      induction n with
      | zero => simp only [pow_zero]; exact cf.1.refl _
      | succ n ih => rw [pow_succ, pow_succ]; exact (cf.2.1 _ _ _ _ ih hcw).1
    have h2 := (cf.2.1 _ _ _ _ (hpowc e)
      (cf.2.1 _ _ _ _ (cf.1.refl (w ^ b * Chr.dirG ℚ Ω (chiP l ψ))) hkap).1).1
    show Congr c (chiO ℚ Ω l c.O ^ (e : ℤ) * Chr.dirG ℚ Ω ψ) (w ^ (e + b) * Chr.dirG ℚ Ω (chiP l ψ))
    rw [zpow_natCast, hψ', show w ^ (e + b) * Chr.dirG ℚ Ω (chiP l ψ)
      = w ^ e * (w ^ b * Chr.dirG ℚ Ω (chiP l ψ) * 1) by rw [mul_one, pow_add, mul_assoc]]
    exact h2
  · intro e
    constructor
    · intro hE σ hσ
      exact (psi_cc Ω l ψ e ((cc_iff σ).1 hσ)).2 hE
    · intro hall
      obtain ⟨σ0, hσ0⟩ := exists_isConjOm (E := ℚ) (Ω := Ω)
      let σ : G ℚ Ω := AlgEquiv.ofRingEquiv (f := σ0) (fun q => by simp)
      have hσ : IsConjOm σ.toRingEquiv := hσ0
      exact (psi_cc Ω l ψ e hσ).1 (hall σ ((cc_iff σ).2 hσ))
end UpperTheory.V.HV
