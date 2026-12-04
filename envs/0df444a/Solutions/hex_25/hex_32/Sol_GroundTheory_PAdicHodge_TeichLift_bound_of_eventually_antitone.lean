-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.bound_of_eventually_antitone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:44:04.456233+00:00
-- url     : https://prove2.me/submissions/add55b40-a60f-403b-adea-d24e3bda3868

import Mathlib
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Definitions.hex_1a.hex_ee.Def_GroundTheory_PAdicHodge_BoundOfEventuallyAntitone

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
omit hRE
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution {c : ℕ → ℝ} (hc0 : ∀ k, 0 ≤ c k) {k1 : ℕ}
    (h : ∀ k ≥ k1, c (k + 1) ≤ c k) : ∃ M, ∀ k, c k ≤ M := by
  refine ⟨∑ j ∈ Finset.range (k1 + 1), c j, fun k => ?_⟩
  have hsum : ∀ j ≤ k1, c j ≤ ∑ j ∈ Finset.range (k1 + 1), c j := fun j hj =>
    Finset.single_le_sum (fun i _ => hc0 i) (Finset.mem_range.2 (by omega))
  rcases le_total k k1 with hk | hk
  · exact hsum k hk
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction i with
    | zero => exact hsum k1 le_rfl
    | succ i ih => exact (h (k1 + i) (by omega)).trans (ih (by omega))
end GroundTheory.PAdicHodge.TeichLift
