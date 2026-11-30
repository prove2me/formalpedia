-- Prove2me | solution 1 for PositivityTheory.Rg.Ming.GermX.KO_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:04:33.036141+00:00
-- url     : https://prove2.me/submissions/034a0571-bb09-49e6-8e84-7a1dd8bf602c

import Definitions.hex_32.hex_e4.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_GermIntegrals_StepSt
import Definitions.hex_fb.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_PointAveraging_MinkowskiBalls_MeasurableSetBallM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThetaGL ValuativeRel PositivityTheory.Tls2.Ming3
open scoped Topology Pointwise
noncomputable section
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Ming PositivityTheory.Rg.Ming.GermX
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.Rg.Ming.GermX
theorem _root_.solution {N : ℕ} {h : GL (Fin N) k} (hh : h ∈ KO k (Fin N)) :
    valuation k ((Matrix.GeneralLinearGroup.det h : kˣ) : k) = 1 := by
  obtain ⟨g, rfl⟩ := hh
  have h1 : valuation k ((Matrix.GeneralLinearGroup.det g : (𝒪[k])ˣ) : 𝒪[k]) ≤ 1 :=
    ((Matrix.GeneralLinearGroup.det g : (𝒪[k])ˣ) : 𝒪[k]).2
  have h3 : valuation k ((Matrix.GeneralLinearGroup.det g : (𝒪[k])ˣ) : 𝒪[k]) *
      valuation k (((Matrix.GeneralLinearGroup.det g)⁻¹ : (𝒪[k])ˣ) : 𝒪[k]) = 1 := by
    rw [← map_mul, ← Subring.coe_mul, Units.mul_inv]
    simp
  have h4 : ((Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map (algebraMap 𝒪[k] k) g) : kˣ) : k) =
      ((Matrix.GeneralLinearGroup.det g : (𝒪[k])ˣ) : 𝒪[k]) := by
    simp only [Matrix.GeneralLinearGroup.map, Matrix.GeneralLinearGroup.val_det_apply]
    exact (RingHom.map_det (algebraMap 𝒪[k] k) g.val).symm
  rw [h4]
  refine le_antisymm h1 ?_
  calc (1 : ValueGroupWithZero k) = _ := h3.symm
    _ ≤ valuation k ((Matrix.GeneralLinearGroup.det g : (𝒪[k])ˣ) : 𝒪[k]) * 1 := by
      gcongr
      exact (((Matrix.GeneralLinearGroup.det g)⁻¹ : (𝒪[k])ˣ) : 𝒪[k]).2
    _ = _ := mul_one _
end PositivityTheory.Rg.Ming.GermX
