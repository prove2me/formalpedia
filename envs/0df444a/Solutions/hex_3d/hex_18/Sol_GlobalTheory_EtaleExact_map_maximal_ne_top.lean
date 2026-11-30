-- Prove2me | solution 1 for GlobalTheory.EtaleExact.map_maximal_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:47:07.500113+00:00
-- url     : https://prove2.me/submissions/c8a66b62-4f11-49b1-805f-0fb9057aba31

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_fd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqTopOfSpanImage
import Theorems.hex_c4.hex_6f.Thm_GlobalTheory_EtaleExact_mem_radical_of_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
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
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.EtaleExact
namespace GlobalTheory.EtaleExact
theorem _root_.solution {O E R : Type} [CommRing O] [IsNoetherianRing O] [CommRing E]
    [CommRing R] (n : ℕ) [NeZero n] (p : ℕ) (hO : ∀ c : O, IsUnit c ∨ ∃ k : ℕ, (p : O) ∣ c ^ k)
    (a : LetA O n →+* E) (hπ : IsUnit (a letπ)) [IsAdicComplete (Ideal.span {(p : E)}) E]
    (hd : ∀ x : E, ∃ (f : LetA O n) (r : ℕ), x * a (letπ ^ r) - a f ∈ Ideal.span {(p : E)})
    (io : E →+* R) (hio : Function.Injective io)
    (hsep : ∀ x : R, (∀ k : ℕ, (p : R) ^ k ∣ x) → x = 0)
    (m : Ideal E) (hm : m.IsMaximal) : m.map io ≠ ⊤ := by
  classical
  intro htop
  have hpm : Ideal.span {(p : E)} ≤ m :=
    (IsAdicComplete.le_jacobson_bot (Ideal.span {(p : E)})).trans
      (sInf_le ⟨bot_le, hm⟩)
  have hrad : (Ideal.span {(p : E)}).radical ≤ m := hm.isPrime.radical_le_iff.2 hpm
  obtain ⟨i, hi⟩ : ∃ i, a (letE i) ∉ m := by
    by_contra h
    push_neg at h
    have h1 : ∑ i, (letE i : LetA O n) = 1 := by
      funext k
      simp [letE, Finset.sum_apply, Pi.single_apply]
    have := m.sum_mem (t := Finset.univ) fun i _ => h i
    rw [← map_sum, h1, map_one] at this
    exact hm.ne_top ((Ideal.eq_top_iff_one _).2 this)
  let ψ : PowerSeries O →+* E := a.comp (Pi.constRingHom (ZMod n) (PowerSeries O))
  have hψ : ∀ f : LetA O n, a (letE i) * a f = a (letE i) * ψ (f i) := by
    intro f
    change _ = a (letE i) * a (Function.const _ (f i))
    rw [← map_mul, ← map_mul]
    congr 1
    funext k
    by_cases hk : k = i
    · subst hk; simp [letE]
    · simp [letE, hk]
  have hidem : a (letE i) * a (letE i) = a (letE i) := by
    rw [hψ]; simp [letE]
  have hx : ∀ x ∈ m, a (letE i) * x ∈ (Ideal.span {(p : E)}).radical := by
    intro x hx
    obtain ⟨f, r, hf⟩ := hd x
    have h1 : a f ∈ m := by
      have := m.sub_mem (m.mul_mem_right (a (letπ ^ r)) hx) (hpm hf)
      rwa [sub_sub_cancel] at this
    have h2 : ψ (f i) ∈ m := by
      have := m.mul_mem_left (a (letE i)) h1
      rw [hψ] at this
      exact (hm.isPrime.mem_or_mem this).resolve_left hi
    have h3 := mem_radical_of_mem p hO ψ hπ m hm.ne_top hrad _ h2
    have h4 : a (letE i) * x * a (letπ ^ r) ∈ (Ideal.span {(p : E)}).radical := by
      have h5 := Ideal.add_mem _ (Ideal.mul_mem_left _ (a (letE i)) (Ideal.le_radical hf))
        (Ideal.mul_mem_left _ (a (letE i)) h3)
      rw [← hψ] at h5
      convert h5 using 1
      ring
    rw [map_pow] at h4
    exact (Ideal.mul_unit_mem_iff_mem _ (hπ.pow r)).1 h4
  let I : Ideal R := Submodule.comap (LinearMap.mulLeft R (io (a (letE i))))
    ((Ideal.span {(p : R)}).radical)
  have hI : m.map io ≤ I := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hxm
    obtain ⟨k, hk⟩ := hx x hxm
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hk
    refine ⟨k, Ideal.mem_span_singleton.2 ⟨io d, ?_⟩⟩
    change (io (a (letE i)) * io x) ^ k = _
    rw [← map_mul, ← map_pow, hd, map_mul, map_natCast]
  have h1 : (1 : R) ∈ I := hI (htop ▸ Submodule.mem_top)
  obtain ⟨k, hk⟩ := h1
  obtain ⟨d, hd⟩ := Ideal.mem_span_singleton.1 hk
  change (io (a (letE i)) * 1) ^ k = _ at hd
  rw [mul_one] at hd
  have hid : IsIdempotentElem (io (a (letE i))) := by
    rw [IsIdempotentElem, ← map_mul, hidem]
  have h2 : (p : R) ∣ io (a (letE i)) := by
    refine ⟨d * io (a (letE i)), ?_⟩
    rw [← mul_assoc, ← hd, ← pow_succ, hid.pow_succ_eq]
  have h3 : io (a (letE i)) = 0 := by
    refine hsep _ fun r => ?_
    have := pow_dvd_pow_of_dvd h2 (r + 1)
    rw [hid.pow_succ_eq] at this
    exact (pow_dvd_pow _ (Nat.le_succ r)).trans this
  apply hi
  rw [hio (h3.trans (map_zero io).symm)]
  exact m.zero_mem
end GlobalTheory.EtaleExact
