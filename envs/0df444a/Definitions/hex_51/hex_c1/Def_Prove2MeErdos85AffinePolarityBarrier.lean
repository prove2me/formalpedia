-- Prove2me | Definitions.hex_51.hex_c1.Def_Prove2MeErdos85AffinePolarityBarrier
-- name    : Prove2MeErdos85AffinePolarityBarrier
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:27:13.478578+00:00
-- url     : https://prove2.me/theorems/51c19220-db3c-56b1-a7ab-61bf57020cce
-- title:
--   A superlinear affine-polarity deletion barrier for Erdős Problem 85 — definitions
-- statement:
--   The affine polarity graph joins distinct field pairs when the sum of their second coordinates is the product of their first coordinates. An injective four-vertex cycle is forbidden even when it has additional chords. The difference counts unordered missing edges.
-- source:
--   Erdős Problem 85, regular candidates and affine polarity partial theorem, https://www.erdosproblems.com/85

import Mathlib

namespace Prove2MeErdos85AffinePolarityBarrier

def polarity (F : Type*) [Field F] : SimpleGraph (F × F) where
  Adj p q := p ≠ q ∧ p.2+q.2=p.1*q.1
  symm := ⟨by intro p q h; simpa only [ne_comm, add_comm, mul_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def FourCycleFree {V : Type*} (G : SimpleGraph V) : Prop :=
  ¬ ∃ x : Fin 4 ↪ V, G.Adj (x 0) (x 1) ∧ G.Adj (x 1) (x 2) ∧
    G.Adj (x 2) (x 3) ∧ G.Adj (x 3) (x 0)

end Prove2MeErdos85AffinePolarityBarrier


