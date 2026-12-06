-- Prove2me | Definitions.hex_f0.hex_d3.Def_SscTours
-- name    : SscTours
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:36.672895+00:00
-- url     : https://prove2.me/theorems/f0d3a34c-e5fa-5893-abde-6dee0f8ab8f6
-- title:
--   Endpoint pairs of the dyadic Hamiltonian-tour triples
-- statement:
--   A tour triple records its start, midpoint and finish. Its two halves are the ordered pairs of adjacent marked vertices.

import Definitions.hex_28.hex_9f.Def_SscInputs

namespace Ssc

structure TourTriple (α : Type) where
  start : α
  mid : α
  finish : α

def TourTriple.ends {α : Type} (t : TourTriple α) := (t.start, t.finish)

def TourTriple.half {α : Type} (t : TourTriple α) (right : Bool) : α × α :=
  if right then (t.mid,t.finish) else (t.start,t.mid)

end Ssc


