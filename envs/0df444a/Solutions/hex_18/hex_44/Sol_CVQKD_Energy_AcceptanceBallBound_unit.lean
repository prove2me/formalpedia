-- Prove2me | solution 1 for CVQKD.Energy.AcceptanceBallBound.unit
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:14:26.126592+00:00
-- url     : https://prove2.me/submissions/12c6731c-cd80-4a31-9620-645bfeb03981

import Definitions.hex_09.hex_72.Def_CVQKD_Energy_Definitions_GaussExt
import Definitions.hex_94.hex_e0.Def_CVQKD_Energy_PhotonTruncation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent

noncomputable section

/-! Accepted masses for an arbitrary measurable weight bounded by the observed
ball. No invariance assumption is needed. The high mass uses the actual
retained optical estimate; the input trace is preserved in the bound. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Energy
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.Operator CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {M : Type*} [Fintype M]

theorem solution {R : ℝ} {a : Amplitudes M → ℝ}
    (hb : AcceptanceBallBound M R a) (α : Amplitudes M) : 0 ≤ a α ∧ a α ≤ 1 := by
  refine ⟨(hb α).1, (hb α).2.trans ?_⟩
  by_cases h : α ∈ amplitudeBall M R <;> simp [h]
