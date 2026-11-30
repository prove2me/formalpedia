-- Prove2me | solution 1 for FD1D.completeHaar_crossTerm_symmetry_of_invariant_swaps
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:44:48.560151+00:00
-- url     : https://prove2.me/submissions/c3f3a54c-5665-49b2-af92-33885161572a

import Definitions.hex_45.hex_b9.Def_FD1D_Transport
import Definitions.hex_41.hex_a1.Def_FD1D_ConcreteTransport
import Definitions.hex_e6.hex_61.Def_FD1D_Symmetry
import Definitions.hex_22.hex_ec.Def_FD1D_Initialization
import Definitions.hex_9a.hex_6c.Def_FD1D_Averaging
import Definitions.hex_77.hex_b8.Def_FD1D_InvariantTransport
import Theorems.hex_61.hex_a5.Thm_FD1D_completeHaarNode_intervalsSeparated_of_depth_eq
import Theorems.hex_b1.hex_24.Thm_FD1D_FiniteLaw_oddSymmetry_mul_of_invariant_neg_fixed
import Theorems.hex_e7.hex_68.Thm_FD1D_FiniteLaw_oddSymmetry_mul_of_invariant_fixed_neg

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
namespace FD1D
theorem _root_.solution
    {L : ℕ} {Ω : Type*} [Fintype Ω]
    (μ : FiniteLaw Ω) (b : Ω → CompleteHaarNode L → ℝ)
    (swap : ∀ d : Fin L, DyadicNode d.val → Equiv.Perm Ω)
    (hinv : ∀ d v, FiniteKernel.LawInvariant μ (swap d v))
    (hflip : ∀ d v ω, b (swap d v ω) ⟨d, v⟩ = -b ω ⟨d, v⟩)
    (hshallower : ∀ d v k w, k.val < d.val →
      ∀ ω, b (swap d v ω) ⟨k, w⟩ = b ω ⟨k, w⟩) :
    ∀ i j, i ≠ j →
      IntervalsSeparated (haarNodeLeft (L := L))
          (haarNodeWidth (L := L)) i j ∨
        μ.OddSymmetry (fun ω => b ω i * b ω j) := by
  intro i j hij
  rcases lt_trichotomy i.1.val j.1.val with hlt | heq | hgt
  · right
    exact FiniteLaw.oddSymmetry_mul_of_invariant_fixed_neg
      μ (swap j.1 j.2) (hinv j.1 j.2)
      (fun ω => b ω i) (fun ω => b ω j)
      (hshallower j.1 j.2 i.1 i.2 hlt)
      (hflip j.1 j.2)
  · left
    exact completeHaarNode_intervalsSeparated_of_depth_eq
      i j (Fin.ext heq) hij
  · right
    exact FiniteLaw.oddSymmetry_mul_of_invariant_neg_fixed
      μ (swap i.1 i.2) (hinv i.1 i.2)
      (fun ω => b ω i) (fun ω => b ω j)
      (hflip i.1 i.2)
      (hshallower i.1 i.2 j.1 j.2 hgt)
end FD1D
