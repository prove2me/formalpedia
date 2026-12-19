-- Prove2me | Definitions.hex_08.hex_f1.Def_P12_MonotoneIntervalsModel
-- name    : P12_MonotoneIntervalsModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T21:22:22.022203+00:00
-- url     : https://prove2.me/theorems/08f150b2-9853-5491-87d2-9bbbf124247e
-- title:
--   Natural-number intervals on a finite preorder
-- statement:
--   Each node j has a lower endpoint L(j) and an upper endpoint U(j) in the natural numbers. A monotone selection assigns a natural number g(j) between the endpoints, with g(i) ≤ g(j) whenever i ≤ j. The preorder has decidable comparison.
-- source:
--   Historical P13 workbench B/P12-monotone-interval-choice-20261208T042800Z/Proof.lean, p12_monotone_interval_choice (SHA-256 ab7513af7864a319c0af84265c92eca62d61d2435eafcd7b36565176f9e308e6).

import Mathlib.Data.Fintype.Defs
import Mathlib.Data.Finset.Lattice.Fold

namespace P12Intervals

def Statement : Prop :=
  ∀ {α : Type*} [Fintype α] [Preorder α] [DecidableRel (fun i j : α => i ≤ j)]
    (L U : α → ℕ),
    (∃ g : α → ℕ, Monotone g ∧ ∀ j, L j ≤ g j ∧ g j ≤ U j) ↔
      ∀ i j, i ≤ j → L i ≤ U j

end P12Intervals


