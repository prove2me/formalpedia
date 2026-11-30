-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_exists_forms_90cc97ab6571
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:26:32.037634+00:00
-- url     : https://prove2.me/submissions/c82a87fa-d37b-4705-8d7d-60f5d246bcd8

import Mathlib
import Definitions.hex_7a.hex_af.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsVertFactorSmooth
import Definitions.hex_19.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorSmooth
import Theorems.hex_61.hex_09.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_aeval_eq_eval_map_07ea7c46862b
import Theorems.hex_93.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_isMultiHomog_comp_9552d548a170
import Theorems.hex_21.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_aeval_comp_76bddadd0de8
import Theorems.hex_13.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorSmooth_mConeMap_of_homog_5c30ae99bf6e
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_81.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_eval_eq_zero_of_mem_mcPts_db46e4f02c8a
import Theorems.hex_05.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mConeMap_of_isMultiHomog_507fb917434b
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
theorem _root_.solution (D : ComponentData II Ψ K ι Ω E) {p : ℕ} (hp : p ∈ D.S)
    {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    ∃ (dG dH : K → ℕ) (G H : MRing ι), IsMultiHomog G dG ∧ IsMultiHomog H dH ∧
      (fun k => (dG k : ℤ) - dH k) = D.vdeg p ∧
      aeval D.y G * aeval D.y (D.vden p) = aeval D.y (D.vnum p) * aeval D.y H ∧
      eval z (map (Int.castRingHom ℂ) H) ≠ 0 := by
  classical
  have hV := D.vertical p hp
  obtain ⟨bf, bg, hf, hg, hb⟩ := hV.degrees
  have hPW : mCoordIdeal D.y ≤ mCoordIdeal z := by
    obtain ⟨S, hS, hPS⟩ := D.arith.2.1.2.1
    rw [hPS, Ideal.span_le]
    intro s hs
    obtain ⟨a, ha⟩ := hS s hs
    have hsP : s ∈ mCoordIdeal D.y := hPS ▸ Ideal.subset_span hs
    have h0 : aeval z s = 0 := by rw [aeval_eq_eval_map]; exact hz.2 s hsP
    show mConeMap z s = 0
    rw [mConeMap_of_isMultiHomog z ha, h0, map_zero, zero_mul]
  have hWprime : (mCoordIdeal z).IsPrime := RingHom.ker_isPrime _
  have hrel : IsRelevant (mCoordIdeal z) := by
    intro k
    obtain ⟨i, hi⟩ := hz.1 k
    refine ⟨i, fun h => hi ?_⟩
    have h' : mConeMap z (X ⟨k, i⟩) = 0 := h
    simpa [mConeMap, X_ne_zero] using h'
  have hpW : (C (p : ℤ) : MRing ι) ∉ mCoordIdeal z := by
    intro h
    have h' : mConeMap z (C (p : ℤ)) = 0 := h
    simp [mConeMap] at h'
    exact (D.S_prime p hp).ne_zero h'
  obtain ⟨u, v, hu, -, huv⟩ := hV.unit_off_fibre _ hWprime hPW hrel hpW
  have hu' : mConeMap z u ≠ 0 := fun h => hu h
  obtain ⟨m, hm⟩ := ne_zero_iff.1 hu'
  set bf' : K →₀ ℕ := Finsupp.equivFunOnFinite.symm bf with hbf'
  set bg' : K →₀ ℕ := Finsupp.equivFunOnFinite.symm bg with hbg'
  have hf' : IsMultiHomog (D.vnum p) ⇑bf' := by simpa [bf'] using hf
  have hg' : IsMultiHomog (D.vden p) ⇑bg' := by simpa [bg'] using hg
  have key : coeff (m + bf') (mConeMap D.y (u * D.vnum p - v * D.vden p)) = 0 := by
    have h0 : mConeMap D.y (u * D.vnum p - v * D.vden p) = 0 := huv
    rw [h0, coeff_zero]
  rw [map_sub, map_mul, map_mul, mConeMap_of_homog _ hf', mConeMap_of_homog _ hg', coeff_sub,
    coeff_mul_monomial, coeff_mul_monomial'] at key
  have hfy : aeval D.y (D.vnum p) ≠ 0 := fun h => hV.num_not_mem (mem_mCoordIdeal_of_aeval_eq_zero _ hf h)
  have hHz : eval z (map (Int.castRingHom ℂ) (comp u m)) ≠ 0 := by
    rwa [← aeval_eq_eval_map, aeval_comp]
  split_ifs at key with hle
  · refine ⟨⇑(m + bf' - bg'), ⇑m, comp v (m + bf' - bg'), comp u m, isMultiHomog_comp _ _,
      isMultiHomog_comp _ _, ?_, ?_, hHz⟩
    · funext k
      rw [← hb]
      have := hle k
      simp only [bf', bg', Finsupp.coe_tsub, Finsupp.coe_add, Pi.sub_apply, Pi.add_apply,
        Finsupp.coe_equivFunOnFinite_symm] at this ⊢
      omega
    · rw [aeval_comp, aeval_comp]
      linear_combination -key
  · exfalso
    rw [sub_zero] at key
    have h0 : aeval D.y (comp u m) = 0 := by
      rw [aeval_comp]
      exact (mul_eq_zero.1 key).resolve_right hfy
    exact hHz (eval_eq_zero_of_mem_mcPts hz (mem_mCoordIdeal_of_aeval_eq_zero _ (isMultiHomog_comp u m) h0))
end GroundTheory.Heights₂.Heights.LowerBoundFree.VertFactorSmooth
