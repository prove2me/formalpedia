-- Prove2me | Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
-- name    : OneMfld_RealIntervals
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T15:31:26.180011+00:00
-- url     : https://prove2.me/theorems/a296afc8-5779-4111-ac84-0e86b7d6bd29
-- title:
--   Real Intervals
-- statement:
--   Definitions and structural lemmas for Real Intervals, from Jim Fowler and Dennis Sweeney (sweeneyde/1mfld; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Classification of compact connected topological 1-manifolds with boundary development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/sweeneyde/1mfld/blob/83e961ba28dd8182e7bae844756aba614eb1512e/OneMfld/RealIntervals.lean

import Mathlib
set_option autoImplicit true
open Set
namespace RealIntervals
inductive BoundedIntervalKind | IooKind | IocKind | IcoKind | IccKind
open BoundedIntervalKind
structure BoundedInterval where
  left_endpoint : ℝ
  right_endpoint : ℝ
  left_lt_right : left_endpoint < right_endpoint
  kind : BoundedIntervalKind
@[simp]
def BoundedInterval_as_set : BoundedInterval → Set ℝ
  | ⟨a, b, _, IooKind⟩ => Ioo a b
  | ⟨a, b, _, IocKind⟩ => Ioc a b
  | ⟨a, b, _, IcoKind⟩ => Ico a b
  | ⟨a, b, _, IccKind⟩ => Icc a b
def isBoundedInterval (X : Set ℝ) :=
  ∃ I : BoundedInterval, X = BoundedInterval_as_set I
def isSingleton (X : Set ℝ) :=
  ∃ a : ℝ, X = {a}
inductive ConnectedRealClassification
  | of_univ : ConnectedRealClassification
  | of_Iio : ℝ → ConnectedRealClassification
  | of_Iic : ℝ → ConnectedRealClassification
  | of_Ioi : ℝ → ConnectedRealClassification
  | of_Ici : ℝ → ConnectedRealClassification
  | of_singleton : ℝ → ConnectedRealClassification
  | of_bounded_interval : BoundedInterval → ConnectedRealClassification
open ConnectedRealClassification
def ConnectedRealClassification_as_set : ConnectedRealClassification → Set ℝ
  | of_univ => univ
  | of_Iio a => Iio a
  | of_Iic a => Iic a
  | of_Ioi a => Ioi a
  | of_Ici a => Ici a
  | of_singleton a => {a}
  | of_bounded_interval I => BoundedInterval_as_set I
def isConnectedRealClassification (X : Set ℝ) :=
  ∃ I : ConnectedRealClassification, X = ConnectedRealClassification_as_set I


