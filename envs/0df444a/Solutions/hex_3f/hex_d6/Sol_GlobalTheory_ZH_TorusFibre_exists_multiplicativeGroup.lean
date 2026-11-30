-- Prove2me | solution 1 for GlobalTheory.ZH.TorusFibre.exists_multiplicativeGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T02:26:08.296597+00:00
-- url     : https://prove2.me/submissions/5f7a2583-df8e-412e-8a7a-601940bdafea

import Mathlib
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_PullChartIsLB
import Definitions.hex_e9.hex_ee.Def_Development_AbelianVarietyTheory_Statements_LocalTrivialization_LocTrivOfRetraction
import Definitions.hex_9d.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LinCombTrivG
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_45.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ShortSquareFormIff
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CoeffSymmSum
import Definitions.hex_d1.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsMultiplicativeGroup
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_ZH_TorusFibre_exists_fibPre
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] SplitExt.free SplitExt.finite
noncomputable section
open GlobalTheory GlobalTheory.ZH
open GlobalTheory.ZH.TorusFibre
variable {k : Type} [Field k]
namespace GlobalTheory.ZH.TorusFibre
theorem _root_.solution (k : Type) [Field k] :
    ∃ (Φ : FibPre k) (q : QuadraticMap ℤ Φ.E.X ℝ) (cls : ZMod 81 → Φ.E.X) (F : ZMod 81 → (Φ.H 1).Sec) (π : Φ.Pol 81),
      Φ.Good 81 q cls F ∧ π.PB.g + Module.finrank ℤ Φ.E.X = 1 ∧ Function.Injective cls := by
  obtain ⟨Φ, e, hP, hG⟩ := exists_fibPre k ℤ
  obtain ⟨π, hπ⟩ := hP 81
  let q₀ : QuadraticMap ℤ ℤ ℝ := (Algebra.linearMap ℤ ℝ).compQuadraticMap QuadraticMap.sq
  have h₀ : Filter.Tendsto q₀ Filter.cofinite Filter.atTop := by
    have h1 : Filter.Tendsto (fun n : ℤ => n * n) Filter.cofinite Filter.atTop := by
      rw [Int.cofinite_eq, Filter.tendsto_sup]
      exact ⟨Filter.tendsto_id.atBot_mul_atBot₀ Filter.tendsto_id, Filter.tendsto_id.atTop_mul_atTop₀ Filter.tendsto_id⟩
    refine (tendsto_intCast_atTop_atTop.comp h1).congr fun n => ?_
    simp [q₀]
  obtain ⟨cls, F, hc, hg⟩ := hG 81 (q₀.comp e.toLinearMap) (h₀.comp e.injective.tendsto_cofinite) (ZMod 81)
    (fun α => (e α : ZMod 81)) (ZMod.intCast_surjective.comp e.surjective) (fun α β => by
      rw [eq_comm, ZMod.intCast_eq_intCast_iff_dvd_sub]
      constructor
      · rintro ⟨m, hm⟩
        refine ⟨e.symm m, e.injective ?_⟩
        rw [map_add, map_nsmul, e.apply_symm_apply, nsmul_eq_mul]; linarith
      · rintro ⟨m, rfl⟩
        exact ⟨e m, by rw [map_add, map_nsmul, nsmul_eq_mul]; ring⟩)
  refine ⟨Φ, _, cls, F, π, hg, ?_, fun i j h => by rw [← hc i, ← hc j, h]⟩
  rw [hπ, e.finrank_eq]; simp
end GlobalTheory.ZH.TorusFibre
