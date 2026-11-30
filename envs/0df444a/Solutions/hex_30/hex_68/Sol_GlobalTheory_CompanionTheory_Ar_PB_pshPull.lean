-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.pshPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:27:00.497819+00:00
-- url     : https://prove2.me/submissions/22ebc250-bc6b-4100-bb8a-427df50cb3e9

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_57.hex_38.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LogInt
import Definitions.hex_3c.hex_fa.Def_ReciprocityTheory_AnalyticForms_LeviForms_TailCut
import Definitions.hex_3e.hex_47.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SingularPotentialLogGrowthPsh
import Theorems.hex_7b.hex_23.Thm_ReciprocityTheory_AnForm_A_isPsh_iff_isLeviPsh_thm
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7e.hex_cd.Thm_ReciprocityTheory_AnForm_levi_comp
import Theorems.hex_05.hex_8a.Thm_ReciprocityTheory_AnForm_levi_congr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (hψ : IsCompatChart A ψ) {O : Set X} (hO : IsOpen O)
    {f : X → ℝ} (hf : A.SmoothOn O f)
    (hl : ∀ j, ∀ y ∈ (A.chart j).target ∩ (A.chart j).symm ⁻¹' O, ∀ w : Fin e → ℂ,
      0 ≤ levi (f ∘ (A.chart j).symm) y w)
    (a : Fin e → ℂ) (c : ℂ) {V : Set (Fin e → ℂ)} (hV : IsOpen V)
    (hVT : ∀ z ∈ V, a + c • z ∈ ψ.target ∧ ψ.symm (a + c • z) ∈ O) :
    ContinuousOn (fun z => f (ψ.symm (a + c • z))) V ∧
      ReciprocityTheory.AnForm.A.IsPsh V (fun z => f (ψ.symm (a + c • z))) := by
  have key : ∀ z ∈ V, ContDiffAt ℝ 2 (fun z => f (ψ.symm (a + c • z))) z ∧
      ∀ w, 0 ≤ levi (fun z => f (ψ.symm (a + c • z))) z w := by
    intro z hz
    obtain ⟨h1, h2⟩ := hVT z hz
    have hTa : AnalyticAt ℂ (fun z : Fin e → ℂ => a + c • z) z :=
      by
      have h : AnalyticAt ℂ (fun z : Fin e → ℂ => (c • ContinuousLinearMap.id ℂ (Fin e → ℂ)) z) z :=
        ContinuousLinearMap.analyticAt _ z
      exact analyticAt_const.add (by simpa using h)
    obtain ⟨j, hj⟩ := A.cover (ψ.symm (a + c • z))
    have hτa : AnalyticAt ℂ ((A.chart j ∘ ψ.symm) ∘ fun z : Fin e → ℂ => a + c • z) z :=
      AnalyticAt.comp ((hψ j).2 (a + c • z) ⟨h1, hj⟩) hTa
    have hmem : ((A.chart j ∘ ψ.symm) ∘ fun z : Fin e → ℂ => a + c • z) z ∈
        (A.chart j).target ∩ (A.chart j).symm ⁻¹' O :=
      ⟨(A.chart j).map_source hj, by
        simpa [Set.mem_preimage, (A.chart j).left_inv hj] using h2⟩
    have hOo := (A.chart j).isOpen_inter_preimage_symm hO
    have hφ : ContDiffAt ℝ 2 (f ∘ (A.chart j).symm)
        (((A.chart j ∘ ψ.symm) ∘ fun z : Fin e → ℂ => a + c • z) z) :=
      ((hf j).contDiffAt (hOo.mem_nhds hmem)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hev : (fun z => f (ψ.symm (a + c • z))) =ᶠ[𝓝 z]
        (f ∘ (A.chart j).symm) ∘ ((A.chart j ∘ ψ.symm) ∘ fun z : Fin e → ℂ => a + c • z) := by
      have hcT : ContinuousAt (fun z => ψ.symm (a + c • z)) z :=
        ContinuousAt.comp (f := fun z : Fin e → ℂ => a + c • z) (ψ.continuousAt_symm h1) hTa.continuousAt
      filter_upwards [hcT.eventually ((A.chart j).open_source.mem_nhds hj)] with z' hz'
      simp [(A.chart j).left_inv hz']
    refine ⟨?_, fun w => ?_⟩
    · have hR : AnalyticAt ℝ ((A.chart j ∘ ψ.symm) ∘ fun z : Fin e → ℂ => a + c • z) z :=
        hτa.restrictScalars
      exact (hφ.comp z hR.contDiffAt).congr_of_eventuallyEq hev
    · rw [levi_congr hev, levi_comp w hτa hφ]
      exact hl j _ hmem _
  refine ⟨fun z hz => (key z hz).1.continuousAt.continuousWithinAt, ?_⟩
  exact (ReciprocityTheory.AnForm.A.isPsh_iff_isLeviPsh_thm e V _ hV
    (fun z hz => (key z hz).1.contDiffWithinAt)).2
      ⟨fun z hz => (key z hz).1.contDiffWithinAt, fun z hz w => (key z hz).2 w⟩
end GlobalTheory.CompanionTheory.Ar.PB
