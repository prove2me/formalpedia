-- Prove2me | solution 1 for PeterfalviProblem.InverseClosed.subfield_eq_bot_or_top
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T07:44:35.078792+00:00
-- url     : https://prove2.me/submissions/6eac4a4c-d0d2-4415-b8d1-974c68867260

import Mathlib.Algebra.Field.Subfield.Basic
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Definitions.hex_1f.hex_95.Def_PeterfalviProblem_Algebra_InverseClosedSubgroup

set_option autoImplicit false
open PeterfalviProblem PeterfalviProblem.InverseClosed
variable {F : Type*} [Field F]
variable (W : AddSubgroup F)
variable [Fintype F] {p q : ℕ} [Fact p.Prime] [CharP F p]
namespace PeterfalviProblem.InverseClosed
theorem _root_.solution (hq : q.Prime) (hcard : Fintype.card F = p ^ q) (K : Subfield F) :
    K = ⊥ ∨ K = ⊤ := by
  classical
  let : Fintype K := Fintype.ofFinite K
  have hpp : p.Prime := Fact.out
  obtain ⟨d, -, hdcard⟩ := FiniteField.card K p
  have hpow : Fintype.card F = Fintype.card K ^ Module.finrank K F := Module.card_eq_pow_finrank
  rw [hcard, hdcard, ← pow_mul] at hpow
  have hexp : q = (d : ℕ) * Module.finrank K F := Nat.pow_right_injective hpp.two_le hpow
  rcases hq.eq_one_or_self_of_dvd (d : ℕ) ⟨_, hexp⟩ with h1 | hqd
  · -- `|K| = p`, so every element of `K` satisfies `x ^ p = x`
    left
    refine le_antisymm (fun x hx => ?_) bot_le
    have hcardK : Fintype.card K = p := by rw [hdcard, h1, pow_one]
    have hfix : (⟨x, hx⟩ : K) ^ p = ⟨x, hx⟩ := by
      have := FiniteField.pow_card (⟨x, hx⟩ : K)
      rwa [hcardK] at this
    refine (Subfield.mem_bot_iff_pow_eq_self F p).mpr ?_
    exact congrArg Subtype.val hfix
  · -- `|K| = |F|`, so the inclusion is onto
    right
    refine le_antisymm le_top (fun x _ => ?_)
    have hcards : Fintype.card K = Fintype.card F := by rw [hdcard, hcard, hqd]
    have hbij : Function.Bijective ((↑) : K → F) :=
      (Fintype.bijective_iff_injective_and_card _).mpr ⟨Subtype.val_injective, hcards⟩
    obtain ⟨k, hk⟩ := hbij.2 x
    exact hk ▸ k.2
end PeterfalviProblem.InverseClosed
