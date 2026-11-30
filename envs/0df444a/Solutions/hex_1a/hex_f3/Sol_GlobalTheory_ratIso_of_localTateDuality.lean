-- Prove2me | solution 1 for GlobalTheory.ratIso_of_localTateDuality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:24:21.453471+00:00
-- url     : https://prove2.me/submissions/26ecb3a3-035f-446a-acf6-4bf46a467acb

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_46.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpanOfLocalCohomologyShape
import Definitions.hex_3c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualLatFiniteFree
import Definitions.hex_55.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinIsoDualLatticeOfLocalTateDualityStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralLocalDualityOfLocalTateDualityStatement
import Definitions.hex_7c.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvIsoOfLocalTateDualityStatement
import Definitions.hex_57.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RationalLocalDualityOfLocalTateDuality
import Theorems.hex_2c.hex_5f.Thm_GlobalTheory_RatDuality_cup_H1_flip_eq_zero
import Theorems.hex_fc.hex_a2.Thm_GlobalTheory_RatDuality_exists_smul_eq_H1_of_ne_zero
import Theorems.hex_3c.hex_e6.Thm_P2M_GlobalTheory_RatDuality_mem_range_j__of_map_eq_zero_1186bf319f06
import Theorems.hex_d0.hex_80.Thm_GlobalTheory_RatDuality_pr_swapLat_q
import Theorems.hex_6f.hex_35.Thm_GlobalTheory_RatDuality_perfectRight_flip
import Theorems.hex_09.hex_c4.Thm_GlobalTheory_RatDuality_frac_smul_eq_zero
import Theorems.hex_ff.hex_b1.Thm_GlobalTheory_RatDuality_exists_eq_of_nondeg
import Theorems.hex_93.hex_a0.Thm_GlobalTheory_ContCocycleDualLattice_exists_smul_mem_dualLat
import Theorems.hex_16.hex_72.Thm_GlobalTheory_ContCocycleDualLattice_isOpen_dualLat
import Theorems.hex_e4.hex_1c.Thm_GlobalTheory_T_finIso_dualLattice_of_localTateDuality
import Theorems.hex_a7.hex_b5.Thm_GlobalTheory_T_integral_localDuality_of_localTateDuality
import Theorems.hex_f5.hex_76.Thm_GlobalTheory_T_invIso_of_localTateDuality
import Theorems.hex_3c.hex_b8.Thm_GlobalTheory_TateTop_Gen_twist
import Theorems.hex_82.hex_ef.Thm_GlobalTheory_dualLat_finite_free
import Theorems.hex_c8.hex_ed.Thm_GlobalTheory_jSpan_holds
import Theorems.hex_e0.hex_6c.Thm_ReciprocityTheory_ChartRestriction_T2_inv_smul_smul_frac


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2
noncomputable section
open GlobalTheory
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 RatDuality
namespace GlobalTheory
theorem _root_.solution : Formalism.GaloisCohomology.LocalTateDualityK → ReciprocityTheory.ChartRestriction.T2.RatIso := by
  intro hLTD p _ K O _ _ _ _ _ _ _ VT VT' _ _ _ _ _ _ _ _ _ _ _ _ _ _ G _ _ hK hO hF i D hD hinj f
  haveI := hD.cs
  haveI := hD.cs'
  obtain ⟨inv', -, -⟩ := GlobalTheory.T.invIso_of_localTateDuality hLTD hK hO hF i hD.cyc
  have hlat' : IsLatticeIn D.T' := by
    refine ⟨Module.Finite.iff_fg.1 (GlobalTheory.dualLat_finite_free D.bT D.T hD.lat hD.perf).1, ?_⟩
    rw [eq_top_iff]
    intro f _
    obtain ⟨c, hc0, hcf⟩ := GlobalTheory.ContCocycleDualLattice.exists_smul_mem_dualLat D hD.lat.1 f
    rw [← inv_smul_smul_frac hc0 f]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hcf)
  have hD' : RealLatG i (swapLat D hD.contT inv'.toLinearMap) :=
    { cyc := hD.cyc
      lat := hlat'
      perf := perfectRight_flip D.bT D.T hD.lat hD.perf
      contT := D.contT'
      openT := GlobalTheory.ContCocycleDualLattice.isOpen_dualLat D hF.emb.isOpen_range hD.lat.1
      t2 := hD.t2'
      t2' := hD.t2
      cs := hD.cs'
      cs' := hD.cs }

  have hq : ∀ z : H1 D.ρT', (∀ a, cupFG D a z = 0) →
      (swapLat D hD.contT inv'.toLinearMap).q z = 0 := fun z hz =>
    GlobalTheory.T.integral_localDuality_of_localTateDuality hLTD hK hO hF i hD' inv'.injective _ fun t => by
      rw [pr_swapLat_q, cup_H1_flip_eq_zero D.ρT D.ρT' (twist D.ε (FractionRing O)) D.bT D.contbT
        D.eqT (D.contbT.comp continuous_swap) (fun g x f => D.eqT g f x) hD.contT D.contT'
        ((swapLat D hD.contT inv'.toLinearMap).j' t) z (hz _), map_zero, map_zero]
  haveI : Module.Finite O (H1 D.ρTl') := GlobalTheory.T.finIso_dualLattice_of_localTateDuality hLTD hK hO i hD
  have hnd : ∀ y : H1 D.ρT', (∀ a, D.invF (cupFG D a y) = 0) → y = 0 := by
    intro y hy
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
    have hπ0 : π ≠ 0 := hπ.ne_zero
    have hmem : ∀ n : ℕ, ∃ yn ∈ LinearMap.range D.j', π ^ n • yn = y := fun n => by
      obtain ⟨yn, hyn⟩ := exists_smul_eq_H1_of_ne_zero D.ρT' (pow_ne_zero n hπ0) y
      refine ⟨yn, mem_range_j'_of_map_eq_zero D yn (hq yn fun a => hinj ?_), hyn⟩
      rw [map_zero]
      apply frac_smul_eq_zero (pow_ne_zero n hπ0)
      have e : π ^ n • D.invF (cupFG D a yn) = D.invF (cupFG D a (π ^ n • yn)) := by
        rw [map_smul, map_smul]
      rw [e, hyn, hy]
    haveI : Module.Finite O (LinearMap.range D.j') := Module.Finite.range D.j'
    obtain ⟨y0, hy0, hy0e⟩ := hmem 0
    have hyR : y ∈ LinearMap.range D.j' := by
      rw [← hy0e]
      exact Submodule.smul_mem _ _ hy0
    have hK0 := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (M := LinearMap.range D.j')
      (IsLocalRing.maximalIdeal O) (IsLocalRing.maximalIdeal.isMaximal O).ne_top
    have hπm : π ∈ IsLocalRing.maximalIdeal O := (IsLocalRing.mem_maximalIdeal π).2 hπ.not_isUnit
    have hin : (⟨y, hyR⟩ : LinearMap.range D.j') ∈
        (⨅ i : ℕ, IsLocalRing.maximalIdeal O ^ i • ⊤ : Submodule O (LinearMap.range D.j')) := by
      rw [Submodule.mem_iInf]
      intro n
      obtain ⟨yn, hyn, hyne⟩ := hmem n
      have e : (⟨y, hyR⟩ : LinearMap.range D.j') = π ^ n • ⟨yn, hyn⟩ := Subtype.ext hyne.symm
      rw [e]
      exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hπm n) Submodule.mem_top
    rw [hK0, Submodule.mem_bot] at hin
    exact congrArg Subtype.val hin
  obtain ⟨a, ha⟩ := exists_eq_of_nondeg ((cupFG D).compr₂ D.invF)
    (fun c hc a => exists_smul_eq_H1_of_ne_zero D.ρT hc a) (LinearMap.range D.j')
    (Module.Finite.iff_fg.1 inferInstance) (fun w => GlobalTheory.jSpan_holds hO hF i hD w) hnd f
  exact ⟨a, ha⟩
end GlobalTheory
