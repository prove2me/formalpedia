-- Prove2me | solution 1 for LevelTowerAlt.precomp_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T09:07:49.618229+00:00
-- url     : https://prove2.me/submissions/b59f8344-3028-4b4e-a55c-5cb9eff0f411

import Mathlib
import Definitions.hex_e5.hex_09.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsEigFrames
import Definitions.hex_f5.hex_6f.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_EmbEquivSymmApply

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
theorem _root_.solution : Function.Injective R.P := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply R.unimod.1
  refine LinearMap.ext fun y => ?_
  have h := R.im x y
  rw [hx, zero_dotProduct, Complex.zero_im] at h
  rw [map_zero, LinearMap.zero_apply]
  exact_mod_cast h.symm
end LevelTowerAlt
