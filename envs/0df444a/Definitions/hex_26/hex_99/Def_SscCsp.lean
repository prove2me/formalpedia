-- Prove2me | Definitions.hex_26.hex_99.Def_SscCsp
-- name    : SscCsp
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:53.551054+00:00
-- url     : https://prove2.me/theorems/26996970-5b69-5e57-93ae-3fe3635cb4e3
-- title:
--   Bounded-occurrence Boolean CSPs and their incidence networks
-- statement:
--   An indexed edge is a variable occurrence in one constraint circuit. Assignments index variables. The network reads bits at occurrences and adds equality checks on variables.

import Definitions.hex_69.hex_63.Def_SscTensor

namespace Ssc

/-- Each occurrence has an index. A constraint reads its occurrences in that order. -/
structure IncidenceCsp (n p e : ℕ) where
  endpoints : Fin e → Fin n × Fin p
  program : Fin p → Circuit

def incidenceNetwork {n p e : ℕ} (I : IncidenceCsp n p e) : Network n p e :=
  ⟨I.endpoints, fun _ => .equal, fun j => .gates (I.program j)⟩

def CspSat {n p e : ℕ} (I : IncidenceCsp n p e) : Prop :=
  ∃ assign : Fin n → Bool, ∀ j, circuitEval (I.program j)
    ((rightEdges (incidenceNetwork I) j).map (fun i => assign (I.endpoints i).1)) = true

/-- The sparse CSP input uses the incidence-network serialization. The left entries
are all equality tags and the precision is fixed by the number of occurrences. -/
def encodeCsp {n p e : ℕ} (I : IncidenceCsp n p e) : List Symbol :=
  encodeNetwork (max 8 n) (e+1) (incidenceNetwork I)

/-- Append unused variables while keeping every occurrence and each circuit. -/
def padCsp {n p e : ℕ} (k : ℕ) (I : IncidenceCsp n p e) : IncidenceCsp (n+k) p e where
  endpoints i := ((I.endpoints i).1.castAdd k, (I.endpoints i).2)
  program := I.program

end Ssc


