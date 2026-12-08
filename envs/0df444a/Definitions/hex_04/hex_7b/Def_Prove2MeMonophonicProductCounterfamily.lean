-- Prove2me | Definitions.hex_04.hex_7b.Def_Prove2MeMonophonicProductCounterfamily
-- name    : Prove2MeMonophonicProductCounterfamily
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:09.414274+00:00
-- url     : https://prove2.me/theorems/047ba106-285f-57bc-9651-f63bbfebb19f
-- title:
--   All-order counterexamples to the independent monophonic product bound — definitions
-- statement:
--   An induced path has distinct vertices, with adjacency exactly between consecutive indices within the list. Proper coloring forbids adjacent vertices in a class. The monophonic restriction also forbids three vertices of one class along any induced path.
-- source:
--   Chandran, Di Stefano, Haritha, Thomas and Tuite, Conjecture 9.3, independent monophonic product, https://arxiv.org/html/2408.13494v2#S9

import Mathlib

namespace Prove2MeMonophonicProductCounterfamily

def InducedPath {n : ℕ} (G : SimpleGraph (Fin n)) (p : List (Fin n)) : Prop :=
  p.Nodup ∧ ∀ i j : Fin p.length, i < j →
    (G.Adj (p.get i) (p.get j) ↔ j.val = i.val+1)

def GoodColoring {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k) : Prop :=
  (∀ x y, G.Adj x y → f x ≠ f y) ∧
  ∀ p : List (Fin n), InducedPath G p → ∀ x ∈ p, ∀ y ∈ p, ∀ z ∈ p,
    x ≠ y → y ≠ z → x ≠ z → f x = f y → f y ≠ f z

noncomputable def monophonic {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin n → Fin k, GoodColoring G f}

end Prove2MeMonophonicProductCounterfamily


