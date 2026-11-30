-- Prove2me | solution 1 for LevelTowerAlt.basis_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:04:51.078342+00:00
-- url     : https://prove2.me/submissions/ea34963f-0f27-4486-bbe6-b1acd37b27be

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply
import Theorems.hex_6a.hex_66.Thm_LevelTowerAlt_imB_P

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexConjugate
noncomputable section
open LevelTowerAlt
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {g : ℕ} {Λ : Type} [AddCommGroup Λ] [Module (𝓞 E) Λ]
  (R : RiemLat E g Λ)
namespace LevelTowerAlt
theorem _root_.solution {ι : Type} [Fintype ι] (e : Module.Basis ι ℤ Λ) :
    LinearIndependent ℝ fun i => R.P (e i) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro r hr j
  obtain ⟨f, hf⟩ := R.unimod.2 (e.coord j)
  have h := congrArg (fun z => imB R z (R.P f)) hr
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, imB_P, hf, map_zero,
    LinearMap.zero_apply] at h
  simpa [Finsupp.single_apply] using h
end LevelTowerAlt
