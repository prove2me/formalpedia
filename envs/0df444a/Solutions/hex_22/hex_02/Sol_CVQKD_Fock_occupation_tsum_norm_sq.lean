-- Prove2me | solution 1 for CVQKD.Fock.occupation_tsum_norm_sq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:07.984347+00:00
-- url     : https://prove2.me/submissions/1ca2e1f3-d42c-435c-a1e5-39250d3320e1

import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability

noncomputable section

/-! Hilbert-sum assembly for concrete finite occupation sectors.
The square-summability and mass identities are explicit hypotheses here; they
must be proved for the actual coherent-sector vectors before these assembly
lemmas yield a coherent-state construction. No orthonormality is assigned to
invariant pair monomials by this module. -/
open Filter
open scoped ENNReal Topology
open CVQKD
open CVQKD.Fock
variable {G : ℕ → Type*} [∀ k, NormedAddCommGroup (G k)]
variable [∀ k, InnerProductSpace ℂ (G k)]
variable {ι : Type*}

theorem solution (degree : ι → ℕ)
    (v : ℕ → lp (fun _ : ι => ℂ) 2)
    (hdegree : ∀ k i, degree i ≠ k → v k i = 0)
    (hv : Summable (fun k => ‖v k‖ ^ 2)) :
    ‖∑' k, v k‖ ^ 2 = ∑' k, ‖v k‖ ^ 2 := by
  let w : ∀ k, occupationDegreeSubspace degree k := fun k => ⟨v k, hdegree k⟩
  let f : lp (fun k => occupationDegreeSubspace degree k) 2 := sectorSeries w hv
  have heq : (occupationDegreeSubspace_orthogonal degree).linearIsometry f = ∑' k, v k := rfl
  rw [← heq, LinearIsometry.norm_map]
  exact sectorSeries_norm_sq w hv
