-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotFinite_proof_8f9f72234480
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:43:27.570337+00:00
-- url     : https://prove2.me/submissions/f66f462c-1999-4841-ae3d-48d810976b39

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_e4.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLiftBirationalAmple
import Definitions.hex_44.hex_4f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionLatticeFinite
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_e9.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCurveCharts
import Definitions.hex_89.hex_54.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PFnFieldTrdeg
import Definitions.hex_fb.hex_46.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveSectionQuotFinite
import Theorems.hex_b0.hex_42.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LiftBirationalAmple_chartLat_form_9f8824d3cbd2
import Theorems.hex_6d.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_aeval_ne_zero_23704efefd3c
import Theorems.hex_e2.hex_07.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_charZero_731492a89249
import Theorems.hex_8a.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_div_mem_ratioField_74ee2f12bd9e
import Theorems.hex_74.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_exists_nat_mul_mem_chartRingZ_5d579ca2f9fd
import Theorems.hex_ff.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveSectionQuotientFinite_finite_curveSectionMod_78454f26fcc9
import Theorems.hex_4e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_mem_curveRing_46da28e9018f
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxSynthPendingDepth 1

section
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
namespace CurveSectionQuotientFinite
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
theorem exists_nat_mul_mem_span (y : (Σ k, ι k) → Ω) (hP : IsArithVar (mCoordIdeal y) 1) {a : K → ℤ}
    {m x : Ω} (hm : m ∈ chartLat y a 1) (hx : x ∈ chartLat y a 1) (hx0 : x ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ (n : Ω) * m ∈ Submodule.span (curveRing y) {x} := by
  classical
  have := charZero y hP.2.2.1
  have key : ∀ c : ∀ k, ι k, ∃ n : ℕ, n ≠ 0 ∧
      ((∀ k, y ⟨k, c k⟩ ≠ 0) → (n : Ω) * (m / x) ∈ chartRingZ y c) := by
    intro c
    by_cases hc : ∀ k, y ⟨k, c k⟩ ≠ 0
    · obtain ⟨n, hn, h⟩ := exists_nat_mul_mem_chartRingZ y hP c hc (div_mem_ratioField y a c hc hm hx)
      exact ⟨n, hn, fun _ => h⟩
    · exact ⟨1, one_ne_zero, fun h => (hc h).elim⟩
  choose N hN0 hN using key
  have hb : ((∏ c, N c : ℕ) : Ω) * (m / x) ∈ curveRing y := by
    rw [mem_curveRing]
    intro c hc
    have e : ((∏ c', N c' : ℕ) : Ω) * (m / x) =
        ((∏ c' ∈ Finset.univ.erase c, N c' : ℕ) : Ω) * ((N c : Ω) * (m / x)) := by
      rw [← Finset.mul_prod_erase Finset.univ N (Finset.mem_univ c)]
      push_cast; ring
    rw [e]
    exact mul_mem (natCast_mem _ _) (hN c hc)
  refine ⟨∏ c, N c, Finset.prod_ne_zero_iff.mpr fun c _ => hN0 c,
    Submodule.mem_span_singleton.mpr ⟨⟨_, hb⟩, ?_⟩⟩
  rw [Subring.smul_def, smul_eq_mul]
  field_simp
end CurveSectionQuotientFinite
end
end GroundTheory.Heights₂.Heights.Targets
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.CoordinateConeArithVar
noncomputable section
open CurveSectionQuotientFinite
theorem solution : CurveSectionQuotFinite.Statement := by
  intro K _ ι _ Ω _ y s d hP hs hsP
  have hxM : aeval y s ∈ chartLat y (fun k => (d k : ℤ)) 1 := HilbertSamuel.LiftBirationalAmple.chartLat_form hs
  have hx0 := aeval_ne_zero y hs hsP
  have hfM := finite_curveSectionMod y hP (fun k => (d k : ℤ))
  have hfg : AddGroup.FG (curveSectionQuot y (fun k => (d k : ℤ)) (aeval y s)) :=
    AddGroup.fg_of_surjective (f := (Submodule.mkQ _).toAddMonoidHom) (Submodule.mkQ_surjective _)
      (hG := Module.Finite.iff_addGroup_fg.mp hfM)
  let _ : Module ℤ (curveSectionQuot y (fun k => (d k : ℤ)) (aeval y s)) := AddCommGroup.toIntModule _
  have hfin : Module.Finite ℤ (curveSectionQuot y (fun k => (d k : ℤ)) (aeval y s)) :=
    Module.Finite.iff_addGroup_fg.mpr hfg
  refine Module.finite_of_fg_torsion _ fun q => ?_
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨n, hn, hnm⟩ := exists_nat_mul_mem_span y hP m.2 hxM hx0
  refine ⟨⟨(n : ℤ), mem_nonZeroDivisors_of_ne_zero (Int.natCast_ne_zero.mpr hn)⟩, ?_⟩
  change ((n : ℤ)) • (Submodule.Quotient.mk m : curveSectionQuot y (fun k => (d k : ℤ)) (aeval y s)) = 0
  rw [natCast_zsmul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
    Submodule.subtype_apply]
  simpa [nsmul_eq_mul] using hnm
