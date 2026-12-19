-- Prove2me | Definitions.hex_84.hex_9c.Def_P06_ActualANDPortEndpointModel
-- name    : P06_ActualANDPortEndpointModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:17:52.57986+00:00
-- url     : https://prove2.me/theorems/849c27d7-5602-52d2-a5d4-897bd473aa0a
-- title:
--   Exact AND encoding on actual CNF split ports
-- statement:
--   A signed-occurrence CNF with real variable and clause side maps, input/output ports, full two-way exact projected AND semantics, and selected cross-side witness edges.
-- source:
--   Combine the public actual-incidence split semantic equivalence with the public rectangle-cover endpoint bound and explicitly construct the independent input assignments.

import Definitions.hex_ae.hex_36.Def_P06_ActualIncidenceSplitBridge

noncomputable section

namespace ActualPorts

open TreewidthEncoding
open TreewidthEncoding.ActualIncidenceSplit

def ExactEncoding {V E W C : Type*} (source target : E → V)
    (inputPort : V → W) (outputPort : E → W) (clauses : C → List (W × Bool)) : Prop :=
  ∀ (input : V → Bool) (output : E → Bool),
    (∃ a : W → Bool, (∀ c, clauseSatisfied a (clauses c)) ∧
      (∀ v, a (inputPort v) = input v) ∧ (∀ e, a (outputPort e) = output e)) ↔
    ∀ e, output e = (input (source e) && input (target e))

def Statement : Prop :=
  ∀ {V E W C : Type*} [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    (source target : E → V) (inputPort : V → W) (outputPort : E → W)
    (clauses : C → List (W × Bool)) (vs : VarSide W) (cs : ClauseSide C)
    [Fintype (S vs)] [Fintype (CS cs)],
    ValidSides vs cs clauses → ExactEncoding source target inputPort outputPort clauses →
    ∀ {k : Nat} (witness : Fin k → E),
      (∀ i, vs (inputPort (source (witness i))) = .left) →
      (∀ i, vs (outputPort (witness i)) = .left) →
      (∀ i, vs (inputPort (target (witness i))) = .right) →
      Function.Injective (fun i => target (witness i)) →
      k ≤ Fintype.card (S vs) + Fintype.card (CS cs)

end ActualPorts


