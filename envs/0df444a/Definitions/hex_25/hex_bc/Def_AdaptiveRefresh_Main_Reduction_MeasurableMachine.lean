-- Prove2me | Definitions.hex_25.hex_bc.Def_AdaptiveRefresh_Main_Reduction_MeasurableMachine
-- name    : AdaptiveRefresh_Main_Reduction_MeasurableMachine
-- status  : Definition
-- author  : @diandian
-- created : 2026-12-15T22:13:21.642682+00:00
-- url     : https://prove2.me/theorems/25bcb538-4245-5d7f-8869-e638bd77e579
-- title:
--   Measurable coordinates for online sparsifier executions
-- statement:
--   The definitions describe measurable machine-state coordinates, Borel graph observations, and the outcome of delivering an update.
-- source:
--   Bernstein et al., §5.4, arXiv:2004.08432v3, https://arxiv.org/pdf/2004.08432v3#page=30

import Definitions.hex_a1.hex_71.Def_AdaptiveRefresh_Main_OnlineMachine

set_option autoImplicit false
open MeasureTheory VehicleRoutingSurvey.Routing Filter
open scoped Topology

namespace AdaptiveRefresh.Main.Reduction

structure MeasurableRAM {α : Type*} [MeasurableSpace α] (q : α → ArithmeticState) : Prop where
  pc : Measurable fun x => (q x).pc
  halted : Measurable fun x => (q x).halted
  nr : ∀ i, Measurable fun x => (q x).nr i
  rr : ∀ i, Measurable fun x => (q x).rr i
  nm : ∀ i, Measurable fun x => (q x).nm i
  rm : ∀ i, Measurable fun x => (q x).rm i

private instance : BorelSpace (List ℝ) := ⟨rfl⟩

private instance : BorelSpace (List ℕ) := ⟨rfl⟩

private def edgeCoordinates (e : Edge) : ℕ × ℕ × ℕ × ℝ := (e.id,e.u,e.v,e.weight)

instance : TopologicalSpace Edge := TopologicalSpace.induced edgeCoordinates inferInstance

noncomputable instance : MeasurableSpace Edge := borel Edge

instance : BorelSpace Edge := ⟨rfl⟩

noncomputable instance : MeasurableSpace Graph := borel Graph

instance : BorelSpace Graph := ⟨rfl⟩

instance : SecondCountableTopology Edge :=
  (show Topology.IsInducing edgeCoordinates from ⟨rfl⟩).secondCountableTopology

noncomputable def deliveryOutcome (n m b : ℕ) (dec : Bool) (G : Graph) (msg : EncodedUpdate) :
    Bool × Graph :=
  let r := deliver n m b dec G msg
  (r.isSome,r.getD G)

private noncomputable def deliveryByFields (n m b : ℕ) (dec : Bool) (G : Graph)
    (ns : List ℕ) (rs : List ℝ) : Bool × Graph := by
  classical
  exact match ns with
  | [0,id,u,v] =>
    let H := G ++ [⟨id,u,v,rs[0]?.getD 0⟩]
    if rs.length = 1 ∧ ¬dec ∧ ValidGraph n H ∧ H.length ≤ m ∧ WeightBound b n H
    then (true,H) else (false,G)
  | [1,id] =>
    if rs.length = 0 ∧ id ∈ G.map Edge.id
    then (true,G.filter (fun e => e.id ≠ id)) else (false,G)
  | _ => (false,G)

structure MeasurableOnlineState {α : Type*} [MeasurableSpace α]
    (s : α → InteractionState) : Prop where
  machine : MeasurableRAM (fun x => (s x).machine)
  graph : Measurable (fun x => (s x).G)
  message : Measurable (fun x => (s x).message)
  history : Measurable (fun x => (s x).history)
  yields : Measurable (fun x => (s x).outputs.length)
  work : Measurable (fun x => (s x).work)
  done : Measurable (fun x => (s x).done)

end AdaptiveRefresh.Main.Reduction


