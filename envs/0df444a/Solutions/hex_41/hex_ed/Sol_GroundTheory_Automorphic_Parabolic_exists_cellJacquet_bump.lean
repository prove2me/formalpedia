-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_cellJacquet_bump
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:32:41.220258+00:00
-- url     : https://prove2.me/submissions/0a7039cc-544e-445b-8e5b-b131f8d5e329

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Theorems.hex_d5.hex_37.Thm_GroundTheory_Automorphic_Parabolic_exists_nonneg_avgOver
import Theorems.hex_6b.hex_4f.Thm_GroundTheory_Automorphic_Parabolic_leviProj_mem_blockUpper_comp
import Theorems.hex_9d.hex_e6.Thm_GroundTheory_Automorphic_Parabolic_permGL_conj_mem_congruenceSubgroup
import Theorems.hex_8e.hex_1b.Thm_GroundTheory_Automorphic_Parabolic_exists_bump_permGL
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_40.hex_72.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_congruenceSubgroup
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_64.hex_fb.Thm_GroundTheory_Automorphic_Parabolic_avgFinite_of_isOpen
import Theorems.hex_17.hex_1b.Thm_GroundTheory_Automorphic_Parabolic_avgOver_eq_zero_of_forall
import Theorems.hex_8c.hex_8e.Thm_GroundTheory_Automorphic_Parabolic_avgOver_mem
import Theorems.hex_88.hex_d6.Thm_GroundTheory_Automorphic_Parabolic_avgOver_mul_right
import Theorems.hex_78.hex_9d.Thm_GroundTheory_Automorphic_Parabolic_cellRep_apply
import Theorems.hex_19.hex_46.Thm_GroundTheory_Automorphic_Parabolic_leviProj_leviIncl
import Theorems.hex_7f.hex_61.Thm_GroundTheory_Automorphic_Parabolic_leviProj_of_mem_levi
import Theorems.hex_7b.hex_cf.Thm_GroundTheory_Automorphic_Parabolic_mem_parabolicIndSpace
import Theorems.hex_23.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_rightStab
import Theorems.hex_a6.hex_7c.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical_iff_leviProj
import Theorems.hex_2f.hex_a3.Thm_GroundTheory_Automorphic_Parabolic_unipotentRadical_le_blockUpper
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_e9.hex_41.Thm_P2M_GroundTheory_Automorphic_Parabolic_leviProj_mem_congruenceSubgroup__c7c7a3a01a19
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W}
variable {Y : Set (GL (Fin n) F)} (hYo : IsOpen Y)
  (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ))
  (hYP : ∀ p ∈ blockUpper F n β, ∀ g ∈ Y, p * g ∈ Y)
  (hYQ : ∀ g ∈ Y, ∀ q ∈ blockUpper F n γ, g * q ∈ Y)
include hYo hCY hYP hYQ
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (J : ℕ) {v : W}
    (hv : ∀ p : blockUpper F n β, (p : GL (Fin n) F) ∈ congruenceSubgroup F n J →
      inflateTwist F n β σ p v = v) :
    ∃ f : parabolicIndSpace F n β σ, ∃ _ : f ∈ supportedIn σ Y,
      (∀ m ∈ levi F n γ, cellJacquet γ w σ f m ≠ 0 →
        ∃ b ∈ cellLeviParabolic F β γ w, ∃ k ∈ levi F n γ ⊓ congruenceSubgroup F n J,
          m = b * k) ∧
      (∀ m, ∀ k ∈ levi F n γ ⊓ congruenceSubgroup F n J,
        cellJacquet γ w σ f (m * k) = cellJacquet γ w σ f m) ∧
      ∃ c : ℂ, c ≠ 0 ∧ cellJacquet γ w σ f 1 = c • Representation.Coinvariants.mk _ v := by
  obtain ⟨f', hf'Y, hf'w, hcl⟩ := exists_bump_permGL hYo hCY hYP J hv
  set QK := blockUpper F n γ ⊓ congruenceSubgroup F n J
  have hQK : IsCompact (QK : Set (GL (Fin n) F)) := by
    rw [Subgroup.coe_inf]
    exact (isCompact_congruenceSubgroup F n J).inter_left (Measures.isClosed_blockUpper F n γ)
  obtain ⟨-, U, hU, hUf⟩ := (mem_parabolicIndSpace σ).1 f'.2
  have hfin : AvgFinite QK (f' : GL (Fin n) F → W) :=
    avgFinite_of_isOpen hQK hU (fun g hg => mem_rightStab.2 fun x => hUf g hg x)
  have hI : avgOver QK (f' : GL (Fin n) F → W) ∈ parabolicIndSpace F n β σ := by
    refine avgOver_mem hfin fun k _ => ?_
    have := (parabolicInd F n β σ k f').2
    convert this using 1
    funext y
    rw [coe_indRep_apply]
  set F'' : parabolicIndSpace F n β σ := ⟨avgOver QK (f' : GL (Fin n) F → W), hI⟩
  have hY : F'' ∈ supportedIn σ Y := fun g hg => avgOver_eq_zero_of_forall fun k hk =>
    hf'Y _ fun hgk => hg (by
      have := hYQ _ hgk _ ((blockUpper F n γ).inv_mem (Subgroup.mem_inf.1 hk).1)
      simpa using this)
  set mk := Representation.Coinvariants.mk (cellRepA β γ w σ)

  have hterm : ∀ u ∈ unipotentRadical F n γ, ∀ k ∈ QK, ∃ r : ℝ, 0 ≤ r ∧
      mk ((f' : GL (Fin n) F → W) (permGL F w * u * k)) = (r : ℂ) • mk v := by
    intro u hu k hk
    by_cases h0 : (f' : GL (Fin n) F → W) (permGL F w * u * k) = 0
    · exact ⟨0, le_rfl, by rw [h0, map_zero]; simp⟩
    · have hkQ := (Subgroup.mem_inf.1 hk).1
      have hkJ := (Subgroup.mem_inf.1 hk).2
      have huQ := unipotentRadical_le_blockUpper hu
      have hy : u * k ∈ blockUpper F n γ := (blockUpper F n γ).mul_mem huQ hkQ
      rw [mul_assoc] at h0
      obtain ⟨x, hxQ, hxP, q, hqQ, hqJ, hyxq, hval⟩ := hcl (u * k) hy h0
      refine ⟨1, zero_le_one, ?_⟩
      rw [mul_assoc, hval]
      set b := leviProj F n γ ⟨x, hxQ⟩
      have hbP : (b : GL (Fin n) F) ∈ blockUpper F n (β ∘ w) := leviProj_mem_blockUpper_comp hxQ hxP
      have hbeq : (b : GL (Fin n) F) = (leviProj F n γ ⟨k, hkQ⟩ : GL (Fin n) F) *
          (leviProj F n γ ⟨q⁻¹, (blockUpper F n γ).inv_mem hqQ⟩ : GL (Fin n) F) := by
        have hx : x = u * k * q⁻¹ := by rw [hyxq]; group
        have e1 : (⟨x, hxQ⟩ : blockUpper F n γ) =
            ⟨u, huQ⟩ * ⟨k, hkQ⟩ * ⟨q⁻¹, (blockUpper F n γ).inv_mem hqQ⟩ := Subtype.ext hx
        show ((leviProj F n γ ⟨x, hxQ⟩ : levi F n γ) : GL (Fin n) F) = _
        rw [e1, map_mul, map_mul, (mem_unipotentRadical_iff_leviProj (p := ⟨u, huQ⟩)).1 hu,
          one_mul]
        rfl
      have hbJ : (b : GL (Fin n) F) ∈ congruenceSubgroup F n J := by
        rw [hbeq]
        exact (congruenceSubgroup F n J).mul_mem
          (leviProj_mem_congruenceSubgroup' (p := ⟨k, hkQ⟩) hkJ)
          (leviProj_mem_congruenceSubgroup' (p := ⟨q⁻¹, (blockUpper F n γ).inv_mem hqQ⟩)
            ((congruenceSubgroup F n J).inv_mem hqJ))
      have haN : x * (b : GL (Fin n) F)⁻¹ ∈ unipotentRadical F n γ := by
        rw [show x * (b : GL (Fin n) F)⁻¹ = ((⟨x, hxQ⟩ * (leviIncl b)⁻¹ : blockUpper F n γ) :
          GL (Fin n) F) from rfl, mem_unipotentRadical_iff_leviProj, map_mul, map_inv,
          leviProj_leviIncl, mul_inv_cancel]
      have haP : x * (b : GL (Fin n) F)⁻¹ ∈ blockUpper F n (β ∘ w) :=
        (blockUpper F n (β ∘ w)).mul_mem hxP ((blockUpper F n (β ∘ w)).inv_mem hbP)
      have hsplit : (⟨x, hxP⟩ : blockUpper F n (β ∘ w)) = ⟨x * (b : GL (Fin n) F)⁻¹, haP⟩ * ⟨b, hbP⟩ :=
        Subtype.ext (by simp)
      have hbv : cellRep β w σ ⟨b, hbP⟩ v = v := by
        rw [cellRep_apply]
        apply hv
        rw [coe_permConj]
        exact permGL_conj_mem_congruenceSubgroup hbJ
      rw [hsplit, map_mul, Module.End.mul_apply, hbv, Complex.ofReal_one, one_smul]
      exact Representation.Coinvariants.mk_self_apply (cellRepA β γ w σ)
        ⟨x * (b : GL (Fin n) F)⁻¹, haN, haP⟩ v
  have hinner : ∀ u ∈ unipotentRadical F n γ, ∃ r : ℝ, 0 ≤ r ∧
      mk (avgOver QK (f' : GL (Fin n) F → W) (permGL F w * u)) = (r : ℂ) • mk v ∧
        (u = 1 → mk v ≠ 0 → 0 < r) := by
    intro u hu
    obtain ⟨r, hr0, hr, hpos⟩ := exists_nonneg_avgOver mk hfin (permGL F w * u) (mk v)
      (fun k hk => hterm u hu k hk)
    refine ⟨r, hr0, hr, fun hu1 hc => hpos 1 one_pos ?_ hc⟩
    subst hu1
    rw [mul_one, hf'w]
    simp
  refine ⟨F'', hY, ?_, ?_, ?_⟩
  ·
    intro m hm hne
    obtain ⟨e, he⟩ := exists_cellSupp σ hYo hCY hY hm
    have hK := isCellCompact_unipotentCompactG (F := F) (γ := γ) e
    rw [cellJacquet_eq_cellEv σ hYo hCY hY hm hK he] at hne
    unfold cellEv at hne
    obtain ⟨u, hu, hu0⟩ : ∃ u ∈ unipotentCompactG (F := F) γ e, cellFun w σ F'' m (1 * u) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hne (by rw [avgOver_eq_zero_of_forall hall, map_zero, smul_zero])
    have huN := hK.1 hu
    obtain ⟨k, hk, hk0⟩ : ∃ k ∈ QK, (f' : GL (Fin n) F → W) (permGL F w * (1 * u) * m * k) ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hu0 (avgOver_eq_zero_of_forall hall)
    have hkQ := (Subgroup.mem_inf.1 hk).1
    have hkJ := (Subgroup.mem_inf.1 hk).2
    have huQ := unipotentRadical_le_blockUpper huN
    have hmQ := levi_le_blockUpper hm
    have hy : u * m * k ∈ blockUpper F n γ :=
      (blockUpper F n γ).mul_mem ((blockUpper F n γ).mul_mem huQ hmQ) hkQ
    obtain ⟨x, hxQ, hxP, q, hqQ, hqJ, hyxq, -⟩ := hcl (u * m * k) hy (by
      rw [show permGL F w * (u * m * k) = permGL F w * (1 * u) * m * k by group]; exact hk0)
    refine ⟨leviProj F n γ ⟨x, hxQ⟩, ⟨(leviProj F n γ ⟨x, hxQ⟩).2,
      leviProj_mem_blockUpper_comp hxQ hxP⟩,
      (leviProj F n γ ⟨q, hqQ⟩ : GL (Fin n) F) * (leviProj F n γ ⟨k, hkQ⟩ : GL (Fin n) F)⁻¹,
      ⟨(levi F n γ).mul_mem (leviProj F n γ ⟨q, hqQ⟩).2
        ((levi F n γ).inv_mem (leviProj F n γ ⟨k, hkQ⟩).2),
      (congruenceSubgroup F n J).mul_mem (leviProj_mem_congruenceSubgroup' (p := ⟨q, hqQ⟩) hqJ)
        ((congruenceSubgroup F n J).inv_mem (leviProj_mem_congruenceSubgroup' (p := ⟨k, hkQ⟩) hkJ))⟩,
      ?_⟩
    have e1 : (⟨u * m * k, hy⟩ : blockUpper F n γ) = ⟨u, huQ⟩ * ⟨m, hmQ⟩ * ⟨k, hkQ⟩ := rfl
    have e2 : (⟨u * m * k, hy⟩ : blockUpper F n γ) = ⟨x, hxQ⟩ * ⟨q, hqQ⟩ := Subtype.ext hyxq
    have h3 := congrArg (fun z => ((leviProj F n γ z : levi F n γ) : GL (Fin n) F)) (e1.symm.trans e2)
    simp only [map_mul, (mem_unipotentRadical_iff_leviProj (p := ⟨u, huQ⟩)).1 huN, one_mul,
      leviProj_of_mem_levi hm, Subgroup.coe_mul] at h3
    calc m = m * (leviProj F n γ ⟨k, hkQ⟩ : GL (Fin n) F) *
          (leviProj F n γ ⟨k, hkQ⟩ : GL (Fin n) F)⁻¹ := by group
      _ = _ := by rw [h3]; group
  ·
    intro m k hk
    have hkQK : k ∈ QK := ⟨levi_le_blockUpper (Subgroup.mem_inf.1 hk).1, (Subgroup.mem_inf.1 hk).2⟩
    have : ∀ K, cellEv γ w σ F'' (m * k) K = cellEv γ w σ F'' m K := by
      intro K
      unfold cellEv cellFun
      congr 3
      funext y
      show avgOver QK (f' : GL (Fin n) F → W) (permGL F w * y * (m * k)) =
        avgOver QK (f' : GL (Fin n) F → W) (permGL F w * y * m)
      rw [← mul_assoc, avgOver_mul_right hfin hkQK]
    unfold cellJacquet
    simp only [this]
  ·
    obtain ⟨e, he⟩ := exists_cellSupp σ hYo hCY hY (levi F n γ).one_mem
    have hK := isCellCompact_unipotentCompactG (F := F) (γ := γ) e
    rw [cellJacquet_eq_cellEv σ hYo hCY hY (levi F n γ).one_mem hK he]
    unfold cellEv
    have hval : ∀ k ∈ unipotentCompactG (F := F) γ e, ∃ r : ℝ, 0 ≤ r ∧
        mk (cellFun w σ F'' 1 (1 * k)) = (r : ℂ) • mk v := by
      intro k hk
      obtain ⟨r, hr0, hr, -⟩ := hinner k (hK.1 hk)
      refine ⟨r, hr0, ?_⟩
      rw [← hr]
      show mk (avgOver QK (f' : GL (Fin n) F → W) (permGL F w * (1 * k) * 1)) = _
      rw [one_mul, mul_one]
    obtain ⟨r', hr'0, hr', hpos'⟩ := exists_nonneg_avgOver mk
      (avgFinite_cellFun σ F'' 1 hK.2.1) 1 (mk v) hval
    rw [hr', smul_smul]
    by_cases hc : mk v = 0
    · exact ⟨1, one_ne_zero, by rw [hc, smul_zero, smul_zero]⟩
    · obtain ⟨r₁, hr₁0, hr₁, hpos₁⟩ := hinner 1 (unipotentRadical F n γ).one_mem
      have hr₁pos := hpos₁ rfl hc
      have hr'pos : 0 < r' := hpos' r₁ hr₁pos (by
        rw [← hr₁]
        show mk (avgOver QK (f' : GL (Fin n) F → W) (permGL F w * 1 * 1)) = _
        rw [mul_one]) hc
      refine ⟨((cellNorm F β γ w (unipotentCompactG γ e) : ℝ) : ℂ) * (r' : ℂ), ?_, rfl⟩
      have h1 : ((cellNorm F β γ w (unipotentCompactG γ e) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (cellNorm_pos (w := w) (β := β) hK).ne'
      have h2 : ((r' : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr'pos.ne'
      exact mul_ne_zero h1 h2
end GroundTheory.Automorphic.Parabolic
