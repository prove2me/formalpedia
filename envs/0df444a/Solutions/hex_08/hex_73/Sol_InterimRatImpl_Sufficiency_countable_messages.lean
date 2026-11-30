-- Prove2me | solution 1 for InterimRatImpl.Sufficiency.countable_messages
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T14:54:38.734849+00:00
-- url     : https://prove2.me/submissions/d618880b-607b-4080-8bfb-ad790ec082f1

import Definitions.hex_30.hex_84.Def_InterimRatImpl_Sufficiency_Canonical
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Set.Countable

namespace InterimRatImpl.Sufficiency

universe u v w
variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] {T : I → Type v} [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] [∀ i, Nonempty (T i)] {A : Type w} [Fintype A] [DecidableEq A]

/-- p. 20: each canonical message space is countable. -/
theorem _root_.solution (E : Env I T A) (fhat : SCF T A)
    (Dstar : DenseLotteries A) :
    ∀ i, Countable (CanonMsg E fhat Dstar i) := by
  intro i
  let C := fun (s : Others T i) =>
    Dstar.carrier ∪ Set.range (fun ti : T i => (fhat (join i ti s)).val)
  letI (s : Others T i) : Countable ↥(C s) :=
    Dstar.countable.union (Set.countable_range _)
  have hc (ti : T i) : Countable ↥(Ystar Dstar E i ti fhat) := by
    let enc : ↥(Ystar Dstar E i ti fhat) → ∀ s : Others T i, ↥(C s) :=
      fun y s => ⟨(y.val s).val, by
        rcases y.property.1 s with hs | ⟨t', ht'⟩
        · exact Or.inl hs
        · exact Or.inr ⟨t', congrArg Subtype.val ht'.symm⟩⟩
    refine Function.Injective.countable (f := enc) ?_
    intro y z h
    apply Subtype.ext
    funext s
    have hv := congrArg (fun point : ↥(C s) => point.val) (congrFun h s)
    exact Subtype.ext hv
  letI (ti : T i) : Countable ↥(Ystar Dstar E i ti fhat) := hc ti
  refine Function.Injective.countable (f := fun msg : CanonMsg E fhat Dstar i =>
    (msg.report, msg.level, msg.challenge, msg.action)) ?_
  rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
  have he : a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
    simpa only [Prod.mk.injEq] using h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := he
  rfl


end InterimRatImpl.Sufficiency
