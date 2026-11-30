-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.BaseEtale.isValueAt_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:46:01.220046+00:00
-- url     : https://prove2.me/submissions/74299c54-4793-452e-8a89-9336b35ab3c9

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_15.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsImg
import Definitions.hex_4a.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PtsOverPt
import Definitions.hex_5b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsValueAtOfTorus
import Definitions.hex_a3.hex_df.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_AevalNeZeroOfNotMem
import Definitions.hex_ec.hex_d0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Values
import Definitions.hex_27.hex_51.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverArithmeticSeventh
import Theorems.hex_56.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_isMultiHomog_rename_block
import Theorems.hex_4a.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_PB_BaseEtale_ev_rename

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {K' : Type} [Fintype K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)] {Ω : Type} [Field Ω]
  {κ : K → K'} {v : (Σ k, ι k) → (Σ k, ι' k)}
namespace GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
theorem _root_.solution (hv : IsBlockMap κ v) (x' : (Σ k, ι' k) → Ω) {d : K → ℕ} {g h : MRing ι} {c : Ω}
    (hg : IsMultiHomog g d) (hh : IsMultiHomog h d) (hy : aeval (x' ∘ v) h ≠ 0)
    (he : aeval (x' ∘ v) g = c * aeval (x' ∘ v) h) {z : (Σ k, ι' k) → ℂ} (hz : ev h (z ∘ v) ≠ 0) :
    IsValueAt x' c z (fr g h (z ∘ v)) := by
  refine ⟨Function.extend κ d 0, rename v g, rename v h, isMultiHomog_rename_block hv hg,
    isMultiHomog_rename_block hv hh, ?_, ?_, ?_, ?_⟩
  · rw [aeval_rename]; exact hy
  · rw [aeval_rename, aeval_rename]; exact he
  · rw [← ev, ev_rename]; exact hz
  · rw [← ev, ← ev, ev_rename, ev_rename, fr]
end GlobalTheory.CompanionTheory.Ar.PB.BaseEtale
