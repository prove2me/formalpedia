-- Prove2me | solution 1 for PvsNP.SaturatedSketchPeriods.saturated_exact_sketch_image_bound
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-28T06:58:29.352948+00:00
-- url     : https://prove2.me/submissions/1aef3a8f-7152-4072-8bde-284bf5fc3727

import Mathlib

set_option autoImplicit false

namespace SaturatedSummaryProof

private theorem binary_double_zero : ∀ value : ZMod 2, value + value = 0 := by decide

/-- A retraction closed on the acceptance set, with a baseline that is
its own unique accepted extension, forces every additive period to be
fixed by that retraction. -/
theorem period_fixed_by_retraction {Address : Type}
    (accepted : Set (Address → ZMod 2)) (retract : Address → Address)
    (idempotent : ∀ x, retract (retract x) = retract x)
    (closed : ∀ f ∈ accepted, f ∘ retract ∈ accepted)
    (hard : Address → ZMod 2) (hardAccepted : hard ∈ accepted)
    (hardFixed : ∀ x, hard (retract x) = hard x)
    (unique : ∀ f ∈ accepted, f ∘ retract = hard → f = hard)
    (delta : Address → ZMod 2) (period : ∀ f ∈ accepted, f + delta ∈ accepted) :
    ∀ x, delta (retract x) = delta x := by
  let change := (hard + delta) ∘ retract + delta
  have changeAccepted : change ∈ accepted := period _ (closed _ (period _ hardAccepted))
  have cofactor : change ∘ retract = hard := by
    funext x
    change (hard (retract (retract x)) + delta (retract (retract x))) + delta (retract x) = hard x
    rw [idempotent, hardFixed, add_assoc, binary_double_zero, add_zero]
  have same := unique change changeAccepted cofactor
  intro x
  have atPoint : (hard (retract x) + delta (retract x)) + delta x = hard x := congrFun same x
  rw [hardFixed, add_assoc] at atPoint
  have cancel : delta (retract x) + delta x = 0 :=
    add_left_cancel (atPoint.trans (add_zero (hard x)).symm)
  simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_iff_add_eq_zero.mpr cancel

private theorem constant_of_false_pins {I : Type} [Fintype I] [DecidableEq I]
    (v : (I → Bool) → ZMod 2)
    (fixed : ∀ i x, v (Function.update x i false) = v x) :
    ∀ x, v x = v (fun _ => false) := by
  let pin (s : Finset I) (x : I → Bool) := fun j => if j ∈ s then false else x j
  have whole (s : Finset I) : ∀ x, v (pin s x) = v x := by
    induction s using Finset.induction_on with
    | empty => intro x; simp [pin]
    | @insert i s fresh ih =>
      intro x
      have same : pin (insert i s) x = Function.update (pin s x) i false := by
        funext j
        by_cases eq : j = i
        · subst j
          simp [pin]
        · simp [pin, eq, Function.update_of_ne]
      rw [same, fixed, ih]
  intro x
  simpa [pin] using (whole Finset.univ x).symm

/-- If every false-pin retraction has a saturated accepted baseline,
then the only possible additive periods are constant tables. -/
theorem period_constant_of_saturated_pins {I : Type} [Fintype I] [DecidableEq I]
    (accepted : Set ((I → Bool) → ZMod 2))
    (closed : ∀ i f, f ∈ accepted → (fun x => f (Function.update x i false)) ∈ accepted)
    (saturated : ∀ i, ∃ hard ∈ accepted,
      (∀ x, hard (Function.update x i false) = hard x) ∧
      ∀ f ∈ accepted, (∀ x, f (Function.update x i false) = hard x) → f = hard)
    (delta : (I → Bool) → ZMod 2) (period : ∀ f ∈ accepted, f + delta ∈ accepted) :
    ∀ x, delta x = delta (fun _ => false) := by
  apply constant_of_false_pins
  intro i x
  obtain ⟨hard, hardAccepted, hardFixed, unique⟩ := saturated i
  apply period_fixed_by_retraction accepted (fun x => Function.update x i false)
    (by intro y; simp) (closed i) hard hardAccepted hardFixed _ delta period x
  intro f hf same
  exact unique f hf (congrFun same)

/-- A collision relation invariant under translating both tables yields
an additive period whenever the sketch determines acceptance. -/
theorem sketch_collision_additive_period {Address Summary : Type}
    (accepted : Set (Address → ZMod 2)) (sketch : (Address → ZMod 2) → Summary)
    (determines : ∀ x y, sketch x = sketch y → (x ∈ accepted ↔ y ∈ accepted))
    (translate : ∀ x y, sketch x = sketch y → ∀ z, sketch (x + z) = sketch (y + z))
    (x y : Address → ZMod 2) (collision : sketch x = sketch y) :
    ∀ f ∈ accepted, f + (x + y) ∈ accepted := by
  intro f inside
  have left : x + (f + x) = f := by
    funext a
    change x a + (f a + x a) = f a
    rw [add_left_comm, binary_double_zero, add_zero]
  have right : y + (f + x) = f + (x + y) := by
    funext a
    change y a + (f a + x a) = f a + (x a + y a)
    rw [add_left_comm, add_comm (y a) (x a)]
  have report := translate x y collision (f + x)
  rw [left, right] at report
  exact (determines _ _ report).mp inside

/-- An exact classifier with translation-invariant sketch collisions
must preserve all input information up to one global bit. -/
theorem saturated_exact_sketch_image_bound {I Summary : Type}
    [Fintype I] [DecidableEq I] [DecidableEq Summary]
    (accepted : Set ((I → Bool) → ZMod 2))
    (closed : ∀ i f, f ∈ accepted → (fun x => f (Function.update x i false)) ∈ accepted)
    (saturated : ∀ i, ∃ hard ∈ accepted,
      (∀ x, hard (Function.update x i false) = hard x) ∧
      ∀ f ∈ accepted, (∀ x, f (Function.update x i false) = hard x) → f = hard)
    (sketch : ((I → Bool) → ZMod 2) → Summary)
    (determines : ∀ x y, sketch x = sketch y → (x ∈ accepted ↔ y ∈ accepted))
    (translate : ∀ x y, sketch x = sketch y → ∀ z, sketch (x + z) = sketch (y + z)) :
    2 ^ Fintype.card (I → Bool) ≤ 2 * (Finset.univ.image sketch).card := by
  classical
  let reports := Finset.univ.image sketch
  let zeroAddress : I → Bool := fun _ => false
  let keep (x : (I → Bool) → ZMod 2) : reports × ZMod 2 :=
    (⟨sketch x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩, x zeroAddress)
  have inj : Function.Injective keep := by
    intro x y reportsEqual
    have collision : sketch x = sketch y := congrArg (fun report => report.1.val) reportsEqual
    have bit : x zeroAddress = y zeroAddress := congrArg Prod.snd reportsEqual
    have period := sketch_collision_additive_period accepted sketch determines translate x y collision
    have invariant := period_constant_of_saturated_pins accepted closed saturated (x + y) period
    funext a
    have equal := invariant a
    change x a + y a = x zeroAddress + y zeroAddress at equal
    rw [bit, binary_double_zero] at equal
    simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_iff_add_eq_zero.mpr equal
  have count := Fintype.card_le_of_injective keep inj
  simpa [Fintype.card_fun, reports, Nat.mul_comm] using count

end SaturatedSummaryProof

theorem solution {I Summary : Type}
    [Fintype I] [DecidableEq I] [DecidableEq Summary]
    (accepted : Set ((I → Bool) → ZMod 2))
    (closed : ∀ i f, f ∈ accepted → (fun x => f (Function.update x i false)) ∈ accepted)
    (saturated : ∀ i, ∃ hard ∈ accepted,
      (∀ x, hard (Function.update x i false) = hard x) ∧
      ∀ f ∈ accepted, (∀ x, f (Function.update x i false) = hard x) → f = hard)
    (sketch : ((I → Bool) → ZMod 2) → Summary)
    (determines : ∀ x y, sketch x = sketch y → (x ∈ accepted ↔ y ∈ accepted))
    (translate : ∀ x y, sketch x = sketch y → ∀ z, sketch (x + z) = sketch (y + z)) :
    2 ^ Fintype.card (I → Bool) ≤ 2 * (Finset.univ.image sketch).card
    := by
  exact SaturatedSummaryProof.saturated_exact_sketch_image_bound accepted closed saturated sketch determines translate
