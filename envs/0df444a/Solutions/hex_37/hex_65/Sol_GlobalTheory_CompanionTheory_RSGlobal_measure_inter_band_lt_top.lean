-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSGlobal.measure_inter_band_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:06:00.483182+00:00
-- url     : https://prove2.me/submissions/02ff33cf-5113-4b7f-9d23-97b6bf0a365a

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_3b.hex_e4.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_Unimodular
import Definitions.hex_01.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FundamentalDomainInvarianceOfDescription
import Theorems.hex_d7.hex_a0.Thm_GlobalTheory_CompanionTheory_RSGlobal_exists_measure_lt_top_slab
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology Set
open GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing ENNReal Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSGlobal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.RSGlobal
theorem _root_.solution (μ : Measure Ad3.R.G2) [μ.IsHaarMeasure] {𝓕 : Set Ad3.R.G2}
    (hF : IsFundamentalDomain (AdelicGLn.diagonal ℚ 2).range 𝓕 μ) : μ (𝓕 ∩ Ad3.R.band) < ⊤ := by
  obtain ⟨E, hE, hcov⟩ := exists_measure_lt_top_slab (K := ℚ) (n := 2) μ
  haveI : Countable (AdelicGLn.diagonal ℚ 2).range :=
    Function.Surjective.countable (AdelicGLn.diagonal ℚ 2).rangeRestrict_surjective
  refine lt_of_le_of_lt ?_ hE
  calc μ (𝓕 ∩ Ad3.R.band) ≤ μ (⋃ γ : (AdelicGLn.diagonal ℚ 2).range, γ • E ∩ 𝓕) := by
        refine measure_mono fun x hx => ?_
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by
          have := Real.exp_one_gt_d9
          linarith
        obtain ⟨γ, hγ⟩ := hcov x hx.2.1 (hx.2.2.le.trans h2)
        refine mem_iUnion.2 ⟨⟨AdelicGLn.diagonal ℚ 2 γ, ⟨γ, rfl⟩⟩⁻¹, ?_, hx.1⟩
        rw [Set.mem_inv_smul_set_iff]
        exact hγ
    _ ≤ ∑' γ : (AdelicGLn.diagonal ℚ 2).range, μ (γ • E ∩ 𝓕) := measure_iUnion_le _
    _ = μ E := (hF.measure_eq_tsum E).symm
end GlobalTheory.CompanionTheory.RSGlobal
