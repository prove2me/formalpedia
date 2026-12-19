-- Prove2me | Definitions.hex_2f.hex_0f.Def_P06_GraphCrossSeparatorModel
-- name    : P06_GraphCrossSeparatorModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T20:29:46.079727+00:00
-- url     : https://prove2.me/theorems/2f0f8b27-c3c4-5985-bb11-4d343dcd0c9d
-- title:
--   Source graph partitions induced by exact AND encodings
-- statement:
--   Defines the near and far endpoints of an edge relative to its output, the removed source vertices and remaining sides, and the partition and marked balance contract for the undirected source graph.
-- source:
--   Reorient the AND endpoints edge by edge, apply the actual endpoint bound in both directions, and transfer marked balance from the incidence decomposition through the input ports.

import Definitions.hex_84.hex_9c.Def_P06_ActualANDPortEndpointModel
import Definitions.hex_48.hex_3d.Def_P06_MarkedIncidenceModel

namespace GraphCross
open TreewidthEncoding TreewidthEncoding.ActualIncidenceSplit MarkedIncidence

variable {V E W : Type*} [DecidableEq V] [Fintype V] [Fintype E]

/-- Orient each edge toward the endpoint away from its output, when crossing. -/
def near (s t : E → V) (i : V → W) (o : E → W) (vs : VarSide W) (e : E) :=
  if vs (i (s e)) = vs (o e) then s e else t e

def far (s t : E → V) (i : V → W) (o : E → W) (vs : VarSide W) (e : E) :=
  if vs (i (s e)) = vs (o e) then t e else s e

def away (a b : E → V) (i : V → W) (o : E → W) (vs : VarSide W) (l r : Side) : Finset V :=
  (Finset.univ.filter fun e => vs (i (a e)) = l ∧ vs (o e) = l ∧ vs (i (b e)) = r).image b

def removed (s t : E → V) (i : V → W) (o : E → W) (vs : VarSide W) : Finset V :=
  let B := Finset.univ.filter fun e => vs (o e) = .separator
  let A := away (near s t i o vs) (far s t i o vs) i o vs
  (Finset.univ.filter fun v => vs (i v) = .separator) ∪ B.image s ∪ B.image t ∪
    A .left .right ∪ A .right .left

def outside (i : V → W) (vs : VarSide W) (Z : Finset V) (d : Side) : Finset V :=
  Finset.univ.filter fun v => v ∉ Z ∧ vs (i v) = d

/-- The two orientations are excluded for each undirected edge. -/
def Partition (s t : E → V) (L Z R : Finset V) : Prop :=
  Disjoint L Z ∧ Disjoint L R ∧ Disjoint Z R ∧ L ∪ Z ∪ R = Finset.univ ∧
  ∀ e, ¬ (s e ∈ L ∧ t e ∈ R) ∧ ¬ (t e ∈ L ∧ s e ∈ R)

def Statement : Prop :=
  ∀ {V E W C : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [Fintype W] [DecidableEq W] [Fintype C] [DecidableEq C]
    (s t : E → V) (i : V → W) (o : E → W) (clauses : C → List (W × Bool)),
    Function.Injective i → Function.Injective o → ActualPorts.ExactEncoding s t i o clauses →
    (∀ (vs : VarSide W) (cs : ClauseSide C), ValidSides vs cs clauses →
      let Z := removed s t i o vs
      Partition s t (outside i vs Z .left) Z (outside i vs Z .right) ∧
      Z.card ≤ 5 * (Fintype.card (S vs) + Fintype.card (CS cs))) ∧
    (∀ {I : Type*} [Fintype I] [DecidableEq I] (D : FiniteTreeDecomposition (occurrenceGraph clauses) I)
      (A : Finset V), ∃ root : I, ∃ L Z R : Finset V,
      Partition s t L Z R ∧ Z.card ≤ 5 * (D.bags root).card ∧
      (D.bags root).card ≤ D.width + 1 ∧
      3 * (L ∩ A).card ≤ 2 * A.card ∧ 3 * (R ∩ A).card ≤ 2 * A.card)

end GraphCross


