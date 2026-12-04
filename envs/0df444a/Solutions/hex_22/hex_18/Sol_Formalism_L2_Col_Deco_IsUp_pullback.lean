-- Prove2me | solution 1 for Formalism.L2.Col.Deco.IsUp.pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T12:35:38.012178+00:00
-- url     : https://prove2.me/submissions/ecf6e1d6-e594-4720-8107-18e3357be845

import Mathlib
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_Columns_AtTOwedV
import Theorems.hex_15.hex_34.Thm_Formalism_L2_Col_Deco_IsUp_sameAt
import Theorems.hex_b3.hex_b3.Thm_Formalism_L2_Col_Deco_IsUp_f_ne
import Theorems.hex_c9.hex_b5.Thm_Formalism_L2_Col_locP_kerAt_eq_of_sameAt
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_60.hex_9e.Thm_Formalism_L2_Col_Deco_IsDn_isUp
import Theorems.hex_e4.hex_f2.Thm_Formalism_L2_Col_Deco_IsUp_diamond
import Theorems.hex_e4.hex_9a.Thm_Formalism_L2_Col_Deco_IsUp_isDn
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.IsUp
theorem _root_.solution {d d₁ d₂ : Deco E n ST SG} (hd : d.Ok) (hd₂ : d₂.Ok) {P P' : ST}
    (hP : MoveHyp ST SG P) (hP' : MoveHyp ST SG P') (hne : P ≠ P') {q q' : 𝓞 E} (hq : q ∈ P.1.asIdeal)
    (hq2 : q ∉ P.1.asIdeal ^ 2) (hq' : q' ∈ P'.1.asIdeal) (hq2' : q' ∉ P'.1.asIdeal ^ 2)
    (h1 : Deco.IsUp P q d d₁) (h2 : Deco.IsUp P' q' d₂ d₁) :
    ∃ d₀ : Deco E n ST SG, d₀.Ok ∧ Deco.IsUp P' q' d₀ d ∧ Deco.IsUp P q d₀ d₂ := by
  classical
  have hne1 : P'.1 ≠ P.1 := fun h => hne (Subtype.ext h).symm
  have hd₁ : d₁.Ok := by
    obtain ⟨x, hx, hfx, rfl⟩ := h1
    exact hd.up P hP hq hq2 hx hfx
  have hs : SameAt P'.1 d.N d₁.N := h1.sameAt hd hP hne1 (hP.st P')
  have hf : d₁.f P' = d.f P' := h1.f_ne hne.symm
  obtain ⟨dn1, dn2⟩ := h2.isDn hd₂ hP' hq' hq2'
  have hN2 : d₂.N = d₁.dnN P' := congrArg Deco.N dn1
  have hloc : localization₂ P'.1.asIdeal (d.dnN P') = localization₂ P'.1.asIdeal d₂.N := by
    rw [hN2, (hd.dnN_spec P' hP'.ne).2.2.2, (hd₁.dnN_spec P' hP'.ne).2.2.2]
    exact locP_kerAt_eq_of_sameAt hd hd₁ P' hs hf
  have ok0 : (d.dn P' (d₂.f P')).Ok := by
    refine hd.dn P' hP' ?_ ?_ ?_ ?_
    · intro x hx y hy
      rw [hloc] at hx hy
      exact hd₂.f_add P' x hx y hy
    · intro a x hx
      rw [hloc] at hx
      exact hd₂.f_smul P' a x hx
    · intro x hx
      rw [hloc] at hx
      exact hd₂.f_off P' x hx
    · obtain ⟨x, hx, hx0⟩ := hd₂.f_ne P'
      have hx' : x ∈ localization₂ P'.1.asIdeal (d.dnN P') := by
        rw [hloc]
        exact le_locP _ _ hx
      obtain ⟨s, hs, hsx⟩ := (mem_locP _ _ _).1 hx'
      refine ⟨s • x, hsx, ?_⟩
      rw [hd₂.f_smul P' s x (le_locP _ _ hx)]
      exact mul_ne_zero (mk_ne_zero hs) hx0
  have f0 : (d.dn P' (d₂.f P')).f P' = d₂.f P' := by simp [Deco.dn]
  have dn0 : Deco.IsDn P' q' d (d.dn P' (d₂.f P')) := by
    refine ⟨by rw [f0], ?_⟩
    intro e he hfe
    rw [f0]
    obtain ⟨a, ha, a', ha', k1, k2⟩ := hs

    have := P'.1.isMaximal
    obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv (mk_ne_zero ha')
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hmem : (t * a') • e ∈ d₁.N := by
      rw [mul_smul]
      exact d₁.N.smul_mem t (k2 e he)
    have hmk : Ideal.Quotient.mk P'.1.asIdeal (t * a') = 1 := by
      rw [map_mul, mul_comm]
      exact hb
    have hval : d₁.f P' ((t * a') • e) = 1 := by
      rw [hf, hd.f_smul P' _ e (le_locP _ _ he), hmk, hfe, one_mul]
    have h3 := dn2 _ hmem hval
    have hqe : q' • e ∈ d₂.at P'.1 := by
      refine (mem_locP _ _ _).2 ⟨t * a', ?_, ?_⟩
      · intro hm
        have : Ideal.Quotient.mk P'.1.asIdeal (t * a') = 0 := Ideal.Quotient.eq_zero_iff_mem.2 hm
        rw [hmk] at this
        exact one_ne_zero this
      · rw [smul_comm, hN2]
        refine (le_sup_left : d₁.kerAt P' ≤ d₁.dnN P') ?_
        rw [hd₁.mem_kerAt]
        refine ⟨d₁.N.smul_mem q' hmem, ?_⟩
        rw [hd₁.f_smul P' q' _ (le_locP _ _ hmem), Ideal.Quotient.eq_zero_iff_mem.2 hq', zero_mul]
    rw [smul_comm, hd₂.f_smul P' _ _ hqe, hmk, one_mul] at h3
    exact h3
  have up0 : Deco.IsUp P' q' (d.dn P' (d₂.f P')) d := dn0.isUp ok0 hd hP' hq' hq2'
  obtain ⟨e₂, oke, k1, k2⟩ := Deco.IsUp.diamond ok0 hP' hP hne.symm hq' hq2' hq hq2 up0 h1
  have he : e₂ = d₂ := by
    have a := (k2.isDn oke hP' hq' hq2').1
    have b : e₂.f P' = d₂.f P' := (k1.f_ne hne.symm).trans f0
    rw [a, b]
    exact dn1.symm
  exact ⟨_, ok0, up0, he ▸ k1⟩
end Deco.IsUp
end Formalism.L2.Col
