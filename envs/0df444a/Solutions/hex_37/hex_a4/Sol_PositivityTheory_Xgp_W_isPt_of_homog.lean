-- Prove2me | solution 1 for PositivityTheory.Xgp.W.isPt_of_homog
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:38:00.509339+00:00
-- url     : https://prove2.me/submissions/5f965f29-fb80-4024-96fc-639191d9ac91

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_32.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagModelBaseProjectionPoints
import Definitions.hex_21.hex_c4.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_MCoordIdealLeOfHomog
import Theorems.hex_7c.hex_a5.Thm_PositivityTheory_Xgp_W_mCoordIdeal_le_of_homog

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Classical
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.W
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Φ : Type} [Field Φ] {L : Type} [Field L]
namespace PositivityTheory.Xgp.W
theorem _root_.solution {y : (Σ k, ι k) → Φ} {z : (Σ k, ι k) → L} (h0 : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0)
    (h : ∀ (f : MRing ι) d, IsMultiHomog f d → aeval y f = 0 → aeval z f = 0) : IsPt y z :=
  ⟨h0, fun _ hf => (RingHom.mem_ker).1 (mCoordIdeal_le_of_homog
    (J := RingHom.ker (aeval z : MRing ι →ₐ[ℤ] L)) (fun f d hd h1 => (RingHom.mem_ker).2 (h f d hd h1)) hf)⟩
end PositivityTheory.Xgp.W
