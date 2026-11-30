-- Prove2me | solution 1 for LefebvreVariations.cfsg_cyclic_sylow
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:08:29.248133+00:00
-- url     : https://prove2.me/submissions/994e194a-57c0-444c-a405-2e791fc2ff03

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

universe u

namespace LefebvreVariations

/-- A finite simple group all of whose Sylow subgroups are cyclic is cyclic of prime order (Hoelder, Burnside, Zassenhaus). Self-contained restatement (the parent's definitions are not imported).
-/
theorem _root_.solution (G : Type u) [Group G] [Finite G] [IsSimpleGroup G]
    (hc : ∀ (p : ℕ) [Fact p.Prime] (P : Sylow p G), IsCyclic P) :
    ∃ p : ℕ, p.Prime ∧ Nonempty (G ≃* Multiplicative (ZMod p))  := by
  have hz : IsZGroup G := ⟨fun p hp P => by
    have : Fact p.Prime := ⟨hp⟩
    exact hc p P⟩
  have hs : Group.IsSolvable G := inferInstance
  have hcomm : ∀ a b : G, a * b = b * a := IsSimpleGroup.comm_iff_isSolvable.2 hs
  letI : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  have hp : (Nat.card G).Prime := IsSimpleGroup.prime_card
  have : Fact (Nat.card G).Prime := ⟨hp⟩
  have hcyc : IsCyclic G := isCyclic_of_prime_card (p := Nat.card G) rfl
  refine ⟨Nat.card G, hp, ⟨?_⟩⟩
  exact (zmodCyclicMulEquiv hcyc).symm


end LefebvreVariations

