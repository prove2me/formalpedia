-- Prove2me | solution 1 for UpperTheory.V.HV.gdIff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:36:58.342961+00:00
-- url     : https://prove2.me/submissions/02a9391c-8365-4961-bb22-003fcd79cd99

import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PsiBar
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_bd.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PartOrd
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_c7.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdIffIndex
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ef.hex_47.Thm_GlobalTheory_CycInertial_coe_gen
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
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
import Theorems.hex_74.hex_3a.Thm_UpperTheory_V_Base_galEmbTop
import Theorems.hex_bd.hex_bf.Thm_UpperTheory_V_Chr_placesQ
import Theorems.hex_35.hex_29.Thm_UpperTheory_V_HV_compIne
import Theorems.hex_55.hex_73.Thm_UpperTheory_V_HV_congrFacts
import Theorems.hex_05.hex_86.Thm_UpperTheory_V_HV_omT
import Theorems.hex_11.hex_b7.Thm_UpperTheory_V_HV_partOrd
import Theorems.hex_1f.hex_9b.Thm_UpperTheory_V_HV_psiBar
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b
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
private theorem gdIff_pow {Γ O : Type} [Group Γ] [CommRing O] [IsDomain O] (χ η : Γ →* Oˣ) {n : ℕ} (hn : n ≠ 0)
    (hχ : ∀ g, χ g ^ n = 1) (h : ∀ g, χ g = 1 → η g = 1) : ∃ j : ℕ, ∀ g, η g = χ g ^ j := by
  classical
  haveI : NeZero n := ⟨hn⟩
  have hle : χ.range ≤ rootsOfUnity n O := by
    rintro _ ⟨g, rfl⟩
    exact (mem_rootsOfUnity _ _).mpr (hχ g)
  haveI : Finite χ.range :=
    Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  obtain ⟨x, hx⟩ := IsCyclic.exists_generator (α := χ.range)
  obtain ⟨g0, hg0⟩ := x.2
  have hpow : ∀ g, ∃ k : ℕ, χ g = χ g0 ^ k := by
    intro g
    obtain ⟨k, hk⟩ : (⟨χ g, g, rfl⟩ : χ.range) ∈ Submonoid.powers x :=
      mem_powers_iff_mem_zpowers.mpr (hx _)
    refine ⟨k, ?_⟩
    have e : ((x ^ k : χ.range) : Oˣ) = χ g := congrArg Subtype.val hk
    rw [SubmonoidClass.coe_pow, ← hg0] at e
    exact e.symm
  have hord : orderOf (χ g0) ≠ 0 :=
    (orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, hχ g0⟩)).ne'
  haveI : NeZero (orderOf (χ g0)) := ⟨hord⟩
  have hηm : η g0 ∈ rootsOfUnity (orderOf (χ g0)) O := by
    rw [mem_rootsOfUnity, ← map_pow]
    apply h
    rw [map_pow, pow_orderOf_eq_one]
  obtain ⟨j, -, hj⟩ := (IsPrimitiveRoot.orderOf (χ g0)).eq_pow_of_mem_rootsOfUnity hηm
  refine ⟨j, fun g => ?_⟩
  obtain ⟨k, hk⟩ := hpow g
  have hker : χ (g * (g0 ^ k)⁻¹) = 1 := by rw [map_mul, map_inv, map_pow, hk, mul_inv_cancel]
  have hη := h _ hker
  rw [map_mul, map_inv, mul_inv_eq_one, map_pow] at hη
  rw [hη, hk, ← hj, ← pow_mul, ← pow_mul, mul_comm]
private theorem gdIff_sign {Γ O : Type} [Group Γ] [CommRing O] [IsDomain O] [CharZero O] (H : Subgroup Γ) (h : H.index = 2) :
    ∃ η : Γ →* Oˣ, η.ker = H ∧ ∀ g, η g ^ 2 = 1 := by
  classical
  have hne : (-1 : Oˣ) ≠ 1 := by
    intro h1
    have h2 := congrArg (fun u : Oˣ => (u : O)) h1
    simp only [Units.val_neg, Units.val_one] at h2
    have h3 : (2 : O) = 0 := by linear_combination -h2
    exact two_ne_zero h3
  let η : Γ →* Oˣ :=
    { toFun := fun g => if g ∈ H then 1 else -1
      map_one' := by simp [H.one_mem]
      map_mul' := by
        intro a b
        by_cases ha : a ∈ H <;> by_cases hb : b ∈ H <;>
          simp [ha, hb, Subgroup.mul_mem_iff_of_index_two h] }
  refine ⟨η, ?_, ?_⟩
  · ext g
    rw [MonoidHom.mem_ker]
    by_cases hg : g ∈ H
    · simp [η, hg]
    · simp [η, hg, hne]
  · intro g
    by_cases hg : g ∈ H
    · simp [η, hg]
    · simp [η, hg]
private theorem gdIff_index (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K] [Algebra K Ω] :
    (galOf ℚ K Ω).index = Module.finrank ℚ K := by
  have : IsAlgClosure K Ω := ⟨IsAlgClosure.isAlgClosed ℚ, Algebra.IsAlgebraic.tower_top (K := ℚ) K⟩
  exact (galEmbTop ℚ K Ω).2.2
end

set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV
namespace UpperTheory.V.HV
theorem _root_.solution :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K] [Algebra K Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (e N : ℕ) [NeZero N]
      (ψ : DirichletCharacter c.O N), (GD Ω K l e ψ ↔ ∃ (w η : G ℚ Ω →* c.Oˣ) (a : ℕ), GDlit c K e ψ w η a) ∧
        ∀ (w η : G ℚ Ω →* c.Oˣ) (a : ℕ), GDlit c K e ψ w η a → Chr.dirG ℚ Ω (chiP l ψ) = Chr.dirG ℚ Ω ψ * (w ^ a)⁻¹ := by
  intro Ω _ _ _ K _ _ _ l _ c e N _ ψ
  have hl : l.Prime := Fact.out
  obtain ⟨A0, hA0⟩ := (Chr.placesQ Ω).1 l hl
  have F1 : ∀ w : G ℚ Ω →* c.Oˣ, IsOmT c w →
      (∀ χ1 χ2 : DirichletCharacter c.O N,
        Chr.dirG ℚ Ω (χ1 * χ2) = Chr.dirG ℚ Ω χ1 * Chr.dirG ℚ Ω χ2) ∧
      (∀ χ : DirichletCharacter c.O N, Chr.dirG ℚ Ω χ⁻¹ = (Chr.dirG ℚ Ω χ)⁻¹) ∧
      (∀ χ1 χ2 : DirichletCharacter c.O N, Chr.dirG ℚ Ω χ1 = Chr.dirG ℚ Ω χ2 → χ1 = χ2) ∧
      Chr.dirG ℚ Ω (1 : DirichletCharacter c.O N) = 1 := by
    intro w hw
    have hm : ∀ χ1 χ2 : DirichletCharacter c.O N,
        Chr.dirG ℚ Ω (χ1 * χ2) = Chr.dirG ℚ Ω χ1 * Chr.dirG ℚ Ω χ2 :=
      fun χ1 χ2 => ((psiBar Ω l c w hw N χ1).2.2.2 χ2).1
    have h1 : Chr.dirG ℚ Ω (1 : DirichletCharacter c.O N) = 1 := by
      have := hm 1 1
      rw [mul_one] at this
      exact (mul_left_cancel (a := Chr.dirG ℚ Ω (1 : DirichletCharacter c.O N))
        (by rw [mul_one]; exact this)).symm
    refine ⟨hm, fun χ => ?_, fun χ1 χ2 h => ((psiBar Ω l c w hw N χ1).2.2.2 χ2).2 h, h1⟩
    apply eq_inv_of_mul_eq_one_left
    rw [← hm, inv_mul_cancel, h1]
  have Uq : ∀ w : G ℚ Ω →* c.Oˣ, IsOmT c w → ∀ u v : ℕ, u < l - 1 → v < l - 1 →
      (∀ σ ∈ Ine A0, w σ ^ u = w σ ^ v) → u = v := by
    intro w hw
    have OM := (omT Ω l c).2 w hw
    have key : ∀ u v : ℕ, u < l - 1 → v < l - 1 → u ≤ v →
        (∀ σ ∈ Ine A0, w σ ^ u = w σ ^ v) → u = v := by
      intro u v hu hv huv h
      have hd : l - 1 ∣ v - u := OM.2.2.2.2.2.2.1 A0 hA0 (v - u) (fun σ hσ => by
        rw [MonoidHom.mem_ker]
        show w σ ^ (v - u) = 1
        have := h σ hσ
        rw [← Nat.add_sub_cancel' huv, pow_add] at this
        exact mul_left_cancel (this.symm.trans (mul_one _).symm))
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
      omega
    intro u v hu hv h
    rcases le_total u v with huv | huv
    · exact key u v hu hv huv h
    · exact (key v u hv hu huv (fun σ hσ => (h σ hσ).symm)).symm
  have TH : ¬ l ∣ orderOf ψ → th0 l ψ = ψ := by
    intro hord
    exact ((partOrd (DirichletCharacter c.O N) l hl ψ
      (Nat.pos_of_ne_zero (fun h0 => hord (h0 ▸ dvd_zero l)))).2.2.2.2.2.1 hord).2
  have HC : ∀ (w η : G ℚ Ω →* c.Oˣ) (a : ℕ), GDlit c K e ψ w η a →
      Chr.dirG ℚ Ω (comp l ψ) = w ^ a ∧
      Chr.dirG ℚ Ω (chiP l ψ) = Chr.dirG ℚ Ω ψ * (w ^ a)⁻¹ ∧ ¬ l ∣ orderOf ψ := by
    intro w η a hL
    obtain ⟨hm, hinv, -, -⟩ := F1 w hL.om
    have hord : ¬ l ∣ orderOf ψ := by
      rw [← (psiBar Ω l c w hL.om N ψ).2.2.1]
      exact hL.ord
    have hth := TH hord
    obtain ⟨b, hb, hcb, -⟩ := (psiBar Ω l c w hL.om N ψ).1
    rw [hth] at hcb
    have hab : a = b := Uq w hL.om a b hL.a_lt hb (fun σ hσ => by
      have e1 := hL.ine A0 hA0 σ hσ
      have e2 := ((compIne Ω N l hl A0 hA0).2 c.O ψ).1 σ hσ
      rw [hcb] at e2
      exact e1.symm.trans e2)
    subst hab
    refine ⟨hcb, ?_, hord⟩
    unfold chiP
    rw [hth, hm, hinv, hcb]
  refine ⟨⟨?_, ?_⟩, fun w η a hL => (HC w η a hL).2.1⟩
  · intro hG
    obtain ⟨⟨w, hw, -⟩, -⟩ := omT Ω l c
    obtain ⟨hm, hinv, -, h1⟩ := F1 w hw
    have OM := (omT Ω l c).2 w hw
    have hord := hG.ord
    have hth := TH hord
    obtain ⟨b, hb, hcb, -⟩ := (psiBar Ω l c w hw N ψ).1
    rw [hth] at hcb
    have hidx : (galOf ℚ K Ω).index = 2 := by rw [gdIff_index, hG.quad]
    obtain ⟨η, hηk, hη2⟩ := gdIff_sign (O := c.O) (galOf ℚ K Ω) hidx
    have hχ' : Chr.dirG ℚ Ω (chiP l ψ) = Chr.dirG ℚ Ω ψ * (w ^ b)⁻¹ := by
      unfold chiP
      rw [hth, hm, hinv, hcb]
    have h2b : l - 1 ∣ 2 * b := by
      rw [← OM.2.2.1]
      apply orderOf_dvd_of_pow_eq_one
      have : Chr.dirG ℚ Ω (comp l ψ ^ 2) = 1 := by rw [hG.ine, h1]
      rw [pow_two, hm, hcb, ← pow_add, ← two_mul] at this
      exact this
    refine ⟨w, η, b, ⟨hw, hηk, hG.l_odd, hG.e_pos, hG.N_even, ?_, ?_, hb, h2b, ?_, hG.quad, hG.imag,
      hG.l_cop, hG.cop, ?_, ?_⟩⟩
    · rw [(psiBar Ω l c w hw N ψ).2.2.1]
      exact hord
    · intro A hA σ hσ
      change Chr.dirG ℚ Ω ψ σ = (w ^ b) σ
      rw [((compIne Ω N l hl A hA).2 c.O ψ).1 σ hσ, hcb]
    · intro σ hσ
      exact ((psiBar Ω l c w hw N ψ).2.1 e).mp hG.par σ hσ
    · intro i j hC
      apply hG.eta
      have hd1 : Chr.dirG ℚ Ω ψ ^ orderOf ψ = 1 := by
        rw [← (psiBar Ω l c w hw N ψ).2.2.1]
        exact pow_orderOf_eq_one _
      have hwS : w ∈ (powMonoidHom (2 * ((l - 1) * orderOf ψ)) : (G ℚ Ω →* c.Oˣ) →* _).ker := by
        rw [MonoidHom.mem_ker, powMonoidHom_apply,
          show 2 * ((l - 1) * orderOf ψ) = (l - 1) * (2 * orderOf ψ) by ring, pow_mul, hw.1, one_pow]
      have hψS : Chr.dirG ℚ Ω ψ ∈
          (powMonoidHom (2 * ((l - 1) * orderOf ψ)) : (G ℚ Ω →* c.Oˣ) →* _).ker := by
        rw [MonoidHom.mem_ker, powMonoidHom_apply,
          show 2 * ((l - 1) * orderOf ψ) = orderOf ψ * (2 * (l - 1)) by ring, pow_mul, hd1, one_pow]
      have hXS := Subgroup.mul_mem _ (Subgroup.pow_mem _ hwS i)
        (Subgroup.pow_mem _ (Subgroup.mul_mem _ hψS (Subgroup.inv_mem _ (Subgroup.pow_mem _ hwS b))) j)
      rw [MonoidHom.mem_ker, powMonoidHom_apply] at hXS
      have hηm : η ^ (2 * ((l - 1) * orderOf ψ)) = 1 := by
        refine MonoidHom.ext fun σ => ?_
        show η σ ^ (2 * ((l - 1) * orderOf ψ)) = 1
        rw [pow_mul, hη2, one_pow]
      have hlm : ¬ l ∣ 2 * ((l - 1) * orderOf ψ) := by
        intro hdiv
        rcases (Nat.Prime.dvd_mul hl).mp hdiv with h2 | h'
        · exact hG.l_odd ((Nat.prime_dvd_prime_iff_eq hl Nat.prime_two).mp h2)
        · rcases (Nat.Prime.dvd_mul hl).mp h' with h3 | h4
          · have := hl.two_le
            have := Nat.le_of_dvd (by omega) h3
            omega
          · exact hord h4
      have heq := (congrFacts Ω l c).2.2.2.2 η _ _ hlm hηm hXS hC
      rw [← OM.1, hχ', ← hηk, heq]
      intro σ hσ
      obtain ⟨hσ1, hσ2⟩ := Subgroup.mem_inf.mp hσ
      rw [MonoidHom.mem_ker] at hσ1 hσ2 ⊢
      show w σ ^ i * ((Chr.dirG ℚ Ω ψ * (w ^ b)⁻¹) σ) ^ j = 1
      rw [hσ2, hσ1, one_pow, one_pow, one_mul]
    · intro hd
      apply hG.gen
      exact (Nat.dvd_add_right h2b).mp (by rw [show 2 * b + 2 * e = 2 * (e + b) by ring]; exact hd)
  · rintro ⟨w, η, a, hL⟩
    obtain ⟨hm, hinv, hinj, h1⟩ := F1 w hL.om
    have OM := (omT Ω l c).2 w hL.om
    obtain ⟨hcomp, hχ', hord⟩ := HC w η a hL
    have h2a : w ^ (2 * a) = 1 := by
      obtain ⟨k, hk⟩ := hL.two_a
      rw [hk, pow_mul, hL.om.1, one_pow]
    refine ⟨hL.l_odd, hL.e_pos, hL.N_even, hord, ?_, ?_, hL.quad, hL.imag, hL.l_cop, hL.cop, ?_, ?_⟩
    · apply hinj
      rw [pow_two, hm, hcomp, h1, ← pow_add, ← two_mul, h2a]
    · exact ((psiBar Ω l c w hL.om N ψ).2.1 e).mpr hL.par
    · intro hle
      obtain ⟨χ', hχ'e⟩ : ∃ χ' : G ℚ Ω →* c.Oˣ, χ' = Chr.dirG ℚ Ω ψ * (w ^ a)⁻¹ := ⟨_, rfl⟩
      rw [← OM.1, hχ', ← hχ'e] at hle
      have hn : orderOf (Chr.dirG ℚ Ω ψ) * (l - 1) ≠ 0 :=
        mul_ne_zero (fun h0 => hL.ord (h0 ▸ dvd_zero l)) (by have := hl.two_le; omega)
      have hwS : w ∈ (powMonoidHom (orderOf (Chr.dirG ℚ Ω ψ) * (l - 1)) :
          (G ℚ Ω →* c.Oˣ) →* _).ker := by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, mul_comm, pow_mul, hL.om.1, one_pow]
      have hψS : Chr.dirG ℚ Ω ψ ∈ (powMonoidHom (orderOf (Chr.dirG ℚ Ω ψ) * (l - 1)) :
          (G ℚ Ω →* c.Oˣ) →* _).ker := by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, pow_mul, pow_orderOf_eq_one, one_pow]
      have hχS : χ' ∈ (powMonoidHom (orderOf (Chr.dirG ℚ Ω ψ) * (l - 1)) :
          (G ℚ Ω →* c.Oˣ) →* _).ker := by
        rw [hχ'e]
        exact Subgroup.mul_mem _ hψS (Subgroup.inv_mem _ (Subgroup.pow_mem _ hwS a))
      rw [MonoidHom.mem_ker, powMonoidHom_apply] at hχS
      have hpowχ : ∀ g, (χ'.comp w.ker.subtype) g ^ (orderOf (Chr.dirG ℚ Ω ψ) * (l - 1)) = 1 :=
        fun g => congrArg (fun f : G ℚ Ω →* c.Oˣ => f g) hχS
      have hker : ∀ g, (χ'.comp w.ker.subtype) g = 1 → (η.comp w.ker.subtype) g = 1 := by
        intro g hg
        have : (g : G ℚ Ω) ∈ η.ker := by
          rw [hL.eta_ker]
          exact hle ⟨g.2, hg⟩
        exact this
      obtain ⟨j, hj⟩ := gdIff_pow (χ'.comp w.ker.subtype) (η.comp w.ker.subtype) hn hpowχ hker
      have hθ : w.ker ≤ (η * (χ' ^ j)⁻¹).ker := by
        intro σ hσ
        rw [MonoidHom.mem_ker]
        show η σ * ((χ' σ) ^ j)⁻¹ = 1
        have := hj ⟨σ, hσ⟩
        rw [show η σ = χ' σ ^ j from this, mul_inv_cancel]
      obtain ⟨b', -, hb'⟩ := OM.2.2.2.2.2.2.2 _ hθ
      apply hL.eta b' j
      rw [← hχ'e]
      have heq : η = w ^ b' * χ' ^ j := by
        rw [← hb']
        exact (inv_mul_cancel_right η (χ' ^ j)).symm
      rw [← heq]
      exact (congrFacts Ω l c).1.refl _
    · intro hd
      apply hL.gen
      rw [show 2 * (e + a) = 2 * e + 2 * a by ring]
      exact dvd_add hd hL.two_a
end UpperTheory.V.HV
