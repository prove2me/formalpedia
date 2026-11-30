-- Prove2me | solution 1 for GlobalTheory.PRep.IsAdmissible.smoothTrace_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-24T21:18:23.665844+00:00
-- url     : https://prove2.me/submissions/1db98421-2ced-43fd-95ae-16d9277db3c5

import Mathlib
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_a4.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHilbertSchmidtOfFiniteDimensional
import Theorems.hex_5a.hex_e6.Thm_GlobalTheory_OpTrace_finRankTrace_smul
import Theorems.hex_33.hex_09.Thm_GlobalTheory_PRep_IsSmooth_smoothOp_smul
import Theorems.hex_7d.hex_95.Thm_GlobalTheory_PRep_IsAdmissible_finiteDimensional_range_smoothOp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ContinuousLinearMap
open scoped InnerProductSpace Pointwise
noncomputable section
open GlobalTheory GlobalTheory.OpTrace
open GlobalTheory.PRep
variable {G V : Type} [Group G] [TopologicalSpace G] [AddCommGroup V] [Module ℂ V]
variable [MeasurableSpace G]
variable [IsTopologicalGroup G] [BorelSpace G] {μ : Measure G} [IsFiniteMeasureOnCompacts μ]
  {ρ : Representation ℂ G V} {f f' : G → ℂ}
namespace GlobalTheory.OpTrace
namespace _root_.GlobalTheory.PRep.IsAdmissible
theorem _root_.solution [μ.IsMulLeftInvariant] (hρ : IsAdmissible ρ)
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) {K : Subgroup G}
    (ho : IsOpen (K : Set G)) (hK : IsCompact (K : Set G)) (c : ℂ) :
    smoothTrace ρ μ (c • f) = c * smoothTrace ρ μ f := by
  have := hρ.finiteDimensional_range_smoothOp (μ := μ) hf hc ho hK
  rw [smoothTrace, hρ.1.smoothOp_smul hf hc, finRankTrace_smul]
  rfl
end _root_.GlobalTheory.PRep.IsAdmissible
end GlobalTheory.OpTrace
