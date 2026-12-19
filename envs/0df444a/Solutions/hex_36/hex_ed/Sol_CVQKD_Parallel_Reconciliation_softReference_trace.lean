-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.softReference_trace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:34.484664+00:00
-- url     : https://prove2.me/submissions/65b264e3-79bb-4cb0-9154-d3fcaea8f2dd

import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Theorems.hex_8d.hex_ed.Thm_CVQKD_Parallel_Reconciliation_announcementEve_trace

noncomputable section

/-! Actual dimension-eight soft announcements applied to a full continuous
XYE witness. The finite honest extension retains the entire original record
until later decoder/acceptance selection. The reference is the explicit
mixture of the literal finite Gaussian cell masses. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]

theorem solution (n : ℕ) (hn : 4 ∣ n) (q : Quantization)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) = 1) :
    (∑ c, realTrace (softReference n hn q s σ μ c)) = 1 :=
  announcementEve_trace n (measurable_canonicalAnnounce n hn q) hs hs0 hσ hσ0 hσ1
