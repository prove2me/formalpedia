-- Prove2me | Definitions.hex_27.hex_f3.Def_P06_DecreasingDiamondCoreModel
-- name    : P06_DecreasingDiamondCoreModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:31:42.81173+00:00
-- url     : https://prove2.me/theorems/27f32c74-80b3-510c-947a-93f54cb35a61
-- title:
--   Finite reduction paths, normal forms and undirected walks
-- statement:
--   Defines finite directed paths including the empty path, cores with no outgoing step, and walks allowing a step in either direction. The contract assumes a strictly decreasing natural weight and a one-step diamond.
-- source:
--   Combined abstract normal-form results from CleanDeletionCore and the P06 deletion normal uniqueness proof. Existence and uniqueness are included together with the walk criterion in a single statement.

import Std

namespace P13CleanDeletion
universe u

inductive Path {α : Type u} (R : α → α → Prop) : α → α → Prop
  | nil (x) : Path R x x
  | more {x y z} : R x y → Path R y z → Path R x z

def Core {α : Type u} (R : α → α → Prop) (x : α) : Prop :=
  ∀ y, ¬ R x y

def StepBoth {α : Type u} (R : α → α → Prop) (x y : α) : Prop :=
  R x y ∨ R y x

def Statement : Prop :=
  ∀ {α : Type u} (R : α → α → Prop) (weight : α → Nat),
    (∀ x y, R x y → weight y < weight x) →
    (∀ x y z, R x y → R x z → y = z ∨ ∃ p, R y p ∧ R z p) →
    (∀ x, ∃ n, Path R x n ∧ Core R n ∧ ∀ m, Path R x m → Core R m → m = n) ∧
    (∀ x y a b, Path R x a → Path R y b → Core R a → Core R b →
      (a = b ↔ Path (StepBoth R) x y))

end P13CleanDeletion


