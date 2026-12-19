-- Prove2me | Definitions.hex_14.hex_f8.Def_P08_LongRingInvariantModel
-- name    : P08_LongRingInvariantModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:37:16.365463+00:00
-- url     : https://prove2.me/theorems/14f80658-e257-5382-b5fe-86e5055cfa1c
-- title:
--   Guarded unit and short-arc steps on natural-number states
-- statement:
--   A state is a predicate on all natural numbers. For a ≤ b, near means b ≤ a+r or n+a ≤ b+r, with the symmetric rule for b ≤ a. A unit step may change only 0 and requires every other occupied position to be near 0. An arc step starts at occupied u, with u < v ≤ u+t or v < u and n+v ≤ u+t. It may change only v and requires every other occupied position to be near u or v. Both steps permit no change when their guards hold. Reach starts at the empty state.
-- source:
--   Historical P13 workbench B/P08-long-ring-invariant-20261208T160800Z/Proof.lean, LongRing.preserve, reachable and cannotGround (SHA-256 65bd563586204856685250366798efd13f3a450a4ce5fb2c786bc82ab2132b4a). Scope from README.md.

import Std

namespace LongRing

abbrev State := Nat → Prop

def near (n r a b : Nat) : Prop :=
  (a ≤ b ∧ (b ≤ a+r ∨ n+a ≤ b+r)) ∨
  (b ≤ a ∧ (a ≤ b+r ∨ n+b ≤ a+r))

def inv (r t : Nat) (s : State) : Prop :=
  (∀ x, s x → x ≤ 2*r+t) ∧ ((∃ x, s x) → ∃ x, s x ∧ x ≤ r)

inductive Step (n r t : Nat) : State → State → Prop
  | unit (a b : State) (same : ∀ x, x ≠ 0 → (a x ↔ b x))
      (guard : ∀ x, x ≠ 0 → b x → near n r 0 x) : Step n r t a b
  | arc (a b : State) (u v : Nat) (tail : a u)
      (forward : (u < v ∧ v ≤ u + t) ∨ (v < u ∧ n+v ≤ u+t))
      (same : ∀ x, x ≠ v → (a x ↔ b x))
      (guard : ∀ x, x ≠ v → a x → near n r u x ∨ near n r v x) : Step n r t a b

inductive Reach (n r t : Nat) : State → Prop
  | start : Reach n r t (fun _ => False)
  | step {a b} : Reach n r t a → Step n r t a b → Reach n r t b

def Statement : Prop :=
  ∀ {n r t : Nat}, 3*r+2*t+1 ≤ n →
    (∀ {a b : State}, Step n r t a b → inv r t a → inv r t b) ∧
    (∀ {s : State}, Reach n r t s → inv r t s) ∧
    (∀ {D : Nat}, 2*r < D → ∀ {s : State}, Reach n r t s → s D →
      (∀ x, x ≠ D → s x → near n r D x) → False)

end LongRing


