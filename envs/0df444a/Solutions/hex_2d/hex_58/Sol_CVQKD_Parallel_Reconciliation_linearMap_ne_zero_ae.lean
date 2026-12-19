-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.linearMap_ne_zero_ae
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:58.103642+00:00
-- url     : https://prove2.me/submissions/c11cb0e9-791d-44e1-8ec0-b6ef30657d85

import Definitions.hex_81.hex_d9.Def_CVQKD_Parallel_Reconciliation_ReferenceCells
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section

/-! Gaussian finite announcement cells with their actual scalar integrals.
This module proves a general isometry-transport interface. Its announcements
are explicit input maps: the final protocol instantiation must supply the
literal block map and its almost-everywhere intertwining identity. No
independence under an arbitrary attack or after acceptance is asserted. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory CVQKD.VirtualSymmetry
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
variable {C : Type*} [MeasurableSpace C] [MeasurableSingletonClass C]

theorem solution (n : ℕ) {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : Outcome n →ₗ[ℝ] V) (hf : f ≠ 0) :
    ∀ᵐ y : Outcome n ∂volume, f y ≠ 0 := by
  rw [ae_iff]
  simp only [not_not]
  have hk : f.ker ≠ ⊤ := by
    intro h
    exact hf (LinearMap.ker_eq_top.mp h)
  change (volume : Measure (Outcome n)) (f.ker : Set (Outcome n)) = 0
  exact Measure.addHaar_submodule (volume : Measure (Outcome n)) f.ker hk
