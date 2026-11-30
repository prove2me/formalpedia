-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN.unitDisc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:14:11.613519+00:00
-- url     : https://prove2.me/submissions/254b79ac-bef9-451b-b8f1-ffd75a14e9e5

import Mathlib
import Definitions.hex_38.hex_3c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThIndep
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Theorems.hex_f5.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_vol_mul_cS_le_one
import Theorems.hex_c2.hex_e7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_sd_int
import Theorems.hex_91.hex_2c.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_adj_step
import Theorems.hex_31.hex_d7.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_spanPow
import Theorems.hex_5f.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_DN_cS_span
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_13.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_cS_span
import Theorems.hex_e0.hex_50.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_CU_conj_conj
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Matrix nonZeroDivisors FractionalIdeal
variable (D : D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
theorem _root_.solution : UnitDisc D := by
  intro N L hL
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 : (1 : D.host.E) ∈ vol D L :=
      Submodule.subset_span ⟨1, fun j => j.elim0, Matrix.det_one.symm⟩
    have h2 : (1 : D.host.E) ∈ CU.cS D (vol D L) := by
      show D.host.conj 1 ∈ vol D L
      rw [map_one]
      exact h1
    rw [Submodule.one_le]
    simpa using Submodule.mul_mem_mul h1 h2
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨U0, hU0, hdet⟩ : ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) D.host.E,
      (∀ j, (fun i => U i j) ∈ L) ∧ U.det ≠ 0 := by
    obtain ⟨b, hbL, hbspan, hbli⟩ := exists_linearIndependent D.host.E (L : Set (Fin (n + 1) → D.host.E))
    have hsp : ⊤ ≤ Submodule.span D.host.E (Set.range ((↑) : b → (Fin (n + 1) → D.host.E))) := by
      rw [Subtype.range_coe, hbspan]
      exact hL.2.1.ge
    let B := Module.Basis.mk hbli hsp
    let e := B.indexEquiv (Pi.basisFun D.host.E (Fin (n + 1)))
    let B' := B.reindex e
    refine ⟨fun i j => B' j i, fun j => ?_, ?_⟩
    · have hBj : B' j = ((e.symm j : b) : Fin (n + 1) → D.host.E) := by
        simp [B', B, Module.Basis.reindex_apply, Module.Basis.mk_apply]
      show B' j ∈ L
      rw [hBj]
      exact hbL (e.symm j).2
    · have h := (Pi.basisFun D.host.E (Fin (n + 1))).isUnit_det B'
      rw [Module.Basis.det_apply] at h
      have hm : (Pi.basisFun D.host.E (Fin (n + 1))).toMatrix B' = fun i j => B' j i := by
        ext i j
        simp [Module.Basis.toMatrix_apply]
      rw [hm] at h
      exact h.ne_zero
  have hfrac : IsFractional (𝓞 D.host.E)⁰ (CU.cS D (vol D L)) := by
    obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective (A := 𝓞 D.host.E) U0.det
    have hd0 : U0.det ∈ vol D L := Submodule.subset_span ⟨U0, hU0, rfl⟩
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_div] at hxy
      exact hdet hxy.symm
    have hyne : algebraMap (𝓞 D.host.E) D.host.E y ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hy
    refine ⟨x, mem_nonZeroDivisors_of_ne_zero hx0, fun c hc => ?_⟩
    have hdc : U0.det * c ∈ (1 : IdE D) :=
      vol_mul_cS_le_one D L (sd_int D hL) (Submodule.mul_mem_mul hd0 hc)
    obtain ⟨r, hr⟩ := Submodule.mem_one.1 hdc
    refine ⟨y * r, ?_⟩
    rw [Algebra.smul_def, map_mul, hr, ← hxy]
    field_simp
  let I'F : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E := ⟨CU.cS D (vol D L), hfrac⟩
  have hne : I'F ≠ 0 := by
    intro h0
    have hm : D.host.conj U0.det ∈ (I'F : Submodule (𝓞 D.host.E) D.host.E) := by
      show D.host.conj (D.host.conj U0.det) ∈ vol D L
      rw [Formalism.HC.HostRaw.conj_conj]
      exact Submodule.subset_span ⟨U0, hU0, rfl⟩
    rw [h0, FractionalIdeal.coe_zero, Submodule.mem_bot] at hm
    exact hdet (by simpa using hm)
  have hI' : (I'F : Submodule (𝓞 D.host.E) D.host.E) =
      Submodule.span (𝓞 D.host.E) (D.host.conj '' {x | ∃ U : Matrix (Fin (n + 1)) (Fin (n + 1)) D.host.E, (∀ j, (fun i => U i j) ∈ L) ∧ x = U.det}) := cS_span D _
  have hinv : ∀ t ∈ ((I'F⁻¹ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : Submodule (𝓞 D.host.E) D.host.E),
      ∀ c ∈ CU.cS D (vol D L), t * c ∈ (1 : IdE D) := by
    intro t ht c hc
    have h := (FractionalIdeal.mem_inv_iff hne).1 (FractionalIdeal.mem_coe.1 ht) c
      (FractionalIdeal.mem_coe.1 (show c ∈ (I'F : Submodule (𝓞 D.host.E) D.host.E) from hc))
    have h2 := FractionalIdeal.mem_coe.2 h
    rwa [FractionalIdeal.coe_one] at h2
  have hclaim : ∀ U : Matrix (Fin (n + 1)) (Fin (n + 1)) D.host.E, (∀ j, (fun i => U i j) ∈ L) →
      ∀ x ∈ ((I'F⁻¹ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : Submodule (𝓞 D.host.E) D.host.E) ^ (n + 1),
      D.host.conj U.det ^ (n + 1 - 1) * x ∈ vol D L := by
    intro U hU x hx
    rw [Submodule.pow_eq_span_pow_set] at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨f, rfl⟩ := Set.mem_pow.1 hy
      rw [List.prod_ofFn]
      exact adj_step D L hL U hU (fun i => (f i : D.host.E)) (fun i => hinv _ (f i).2)
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [mul_add]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ha
  have hA := spanPow I'F hne _ hI' (n + 1 - 1)
  have hC : (I'F : Submodule (𝓞 D.host.E) D.host.E) ^ (n + 1 - 1) *
      ((I'F⁻¹ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : Submodule (𝓞 D.host.E) D.host.E) ^ (n + 1)
        ≤ vol D L := by
    refine Submodule.mul_le.2 fun x hx y hy => ?_
    have hx' := hA hx
    clear hx
    induction hx' using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨s, ⟨d, ⟨U, hU, rfl⟩, rfl⟩, rfl⟩ := hz
      exact hclaim U hU y hy
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul r a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha
  have hD : ((I'F⁻¹ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : Submodule (𝓞 D.host.E) D.host.E)
      ≤ vol D L := by
    have heq : I'F ^ (n + 1 - 1) * I'F⁻¹ ^ (n + 1) = I'F⁻¹ := by
      rw [Nat.add_sub_cancel, pow_succ, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow,
        one_mul]
    rw [← heq, FractionalIdeal.coe_mul, FractionalIdeal.coe_pow, FractionalIdeal.coe_pow]
    exact hC
  calc (1 : IdE D)
        = ((I'F⁻¹ * I'F : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : Submodule (𝓞 D.host.E) D.host.E) := by
          rw [inv_mul_cancel₀ hne, FractionalIdeal.coe_one]
    _ = ((I'F⁻¹ : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : Submodule (𝓞 D.host.E) D.host.E) *
          (I'F : Submodule (𝓞 D.host.E) D.host.E) := FractionalIdeal.coe_mul _ _
    _ ≤ vol D L * CU.cS D (vol D L) :=
        Submodule.mul_le.2 fun x hx y hy => Submodule.mul_mem_mul (hD hx) hy
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.DN
