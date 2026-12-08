-- Prove2me | Definitions.hex_a6.hex_c3.Def_Prove2MeFranklCyclicSpanFour
-- name    : Prove2MeFranklCyclicSpanFour
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:04.308001+00:00
-- url     : https://prove2.me/theorems/a6c379e0-89e5-57f4-b0f6-6df36ca76c23
-- title:
--   Frankl’s bound for generators supported in four consecutive cyclic positions — definitions
-- statement:
--   The family of unions consists of distinct unions of all subcollections of the finite generator family, including the empty subcollection. A point’s frequency counts each union containing it once. A generator fits in the window if each member has offset zero through three from a common anchor modulo n.
-- source:
--   Frankl’s union-closed sets conjecture, arbitrary cyclic span-four subclass, https://arxiv.org/abs/2607.24414

import Mathlib

namespace Prove2MeFranklCyclicSpanFour

def Generated {V : Type*} [DecidableEq V] (F : Finset (Finset V)) : Finset (Finset V) :=
  F.powerset.image (fun T => T.biUnion id)

def frequency {V : Type*} [DecidableEq V] (F : Finset (Finset V)) (x : V) : ℕ :=
  ((Generated F).filter (fun T => x ∈ T)).card

def SpanFour {n : ℕ} (B : Finset (Fin n)) : Prop :=
  ∃ a : Fin n, ∀ x ∈ B, ∃ j : Fin 4, x.val=(a.val+j.val)%n

end Prove2MeFranklCyclicSpanFour


