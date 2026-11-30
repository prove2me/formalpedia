-- Prove2me | solution 1 for GroundTheory.Automorphic.CuspidalProjection.avgWeight_mul_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T13:36:40.1199+00:00
-- url     : https://prove2.me/submissions/b944395d-71a0-4be0-9f60-8cdeba5f6833

import Mathlib
import Definitions.hex_ad.hex_f1.Def_GroundTheory_AutomorphicForms_CuspidalProjection_Unfold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalProjection
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  {B : Type*} [AddCommGroup B] [TopologicalSpace B] [IsTopologicalAddGroup B]
  [SecondCountableTopology B] [T2Space B] [MeasurableSpace B] [BorelSpace B]
  {u : B → G}
variable {ν : Measure B}
namespace GroundTheory.Automorphic.CuspidalProjection
theorem _root_.solution [ν.IsAddLeftInvariant] (hu : IsProperHom u) (β : G → ℝ) (b' : B)
    (z : G) : avgWeight ν u β (u b' * z) = avgWeight ν u β z := by
  unfold avgWeight
  have h : ∀ b, u (-b) * (u b' * z) = u (-(b - b')) * z := fun b => by
    rw [← mul_assoc, ← hu.map_add, neg_sub, sub_eq_add_neg, add_comm b' (-b)]
  simp_rw [h]
  exact lintegral_sub_right_eq_self (fun b => ENNReal.ofReal (β (u (-b) * z))) b'
end GroundTheory.Automorphic.CuspidalProjection
