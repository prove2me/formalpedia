-- Prove2me | solution 1 for PvsNP.boolean_local_rule_has_monotone_dual_rail_extension
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:57.755022+00:00
-- url     : https://prove2.me/submissions/beacb217-13cb-46f6-9efa-89dcd772666e

import Mathlib

set_option autoImplicit false

namespace PvsNP.DualRailLocalRule

/-- The two rails specify independently which Boolean values are allowed.
More available rails can only permit more outputs. -/
def lifted {Slot : Type*} (f : (Slot → Bool) → Bool)
    (rail : Slot → Bool → Prop) (output : Bool) : Prop :=
  ∃ input : Slot → Bool, (∀ k, rail k (input k)) ∧ f input = output

theorem lift_monotone {Slot : Type*} (f : (Slot → Bool) → Bool)
    (old new : Slot → Bool → Prop) (inclusion : ∀ k b, old k b → new k b) (out : Bool) :
    lifted f old out → lifted f new out := by
  rintro ⟨input, valid, value⟩
  exact ⟨input, fun k => inclusion k _ (valid k), value⟩

/-- On complementary rails the monotone extension is exactly
the original Boolean rule on the represented input. -/
theorem lift_exact_on_singletons {Slot : Type*} (f : (Slot → Bool) → Bool)
    (actual : Slot → Bool) (out : Bool) :
    lifted f (fun k b => b = actual k) out ↔ f actual = out := by
  constructor
  · rintro ⟨input, agrees, eq⟩
    simpa [funext agrees] using eq
  · exact fun eq => ⟨actual, fun _ => rfl, eq⟩

/-- Exact output rails in one step follow from exact input rails. -/
theorem lift_exact_on_rails {Slot : Type*} (f : (Slot → Bool) → Bool)
    (rail : Slot → Bool → Prop) (actual : Slot → Bool) (out : Bool)
    (exactRail : ∀ k b, rail k b ↔ b = actual k) :
    lifted f rail out ↔ f actual = out := by
  have eq : rail = fun k b => b = actual k := by
    funext k b
    exact propext (exactRail k b)
  rw [eq]
  exact lift_exact_on_singletons f actual out

end PvsNP.DualRailLocalRule

theorem solution {Slot : Type} (f : (Slot → Bool) → Bool) :
    let lift := fun (rail : Slot → Bool → Prop) (output : Bool) =>
      ∃ input : Slot → Bool, (∀ k, rail k (input k)) ∧ f input = output
    (∀ old new, (∀ k b, old k b → new k b) → ∀ out, lift old out → lift new out) ∧
    (∀ actual out, lift (fun k b => b = actual k) out ↔ f actual = out) := by
  exact ⟨fun old new incl out => PvsNP.DualRailLocalRule.lift_monotone f old new incl out,
    PvsNP.DualRailLocalRule.lift_exact_on_singletons f⟩
