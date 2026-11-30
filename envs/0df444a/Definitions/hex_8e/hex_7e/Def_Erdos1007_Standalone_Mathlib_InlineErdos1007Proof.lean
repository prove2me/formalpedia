-- Prove2me | Definitions.hex_8e.hex_7e.Def_Erdos1007_Standalone_Mathlib_InlineErdos1007Proof
-- name    : Erdos1007_Standalone_Mathlib_InlineErdos1007Proof
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-26T06:54:05.017328+00:00
-- url     : https://prove2.me/theorems/8e7efab0-78f0-4f91-a18b-1a613f525ff9
-- title:
--   Inline Erdos1007 Proof
-- statement:
--   Definitions and structural lemmas for Inline Erdos1007 Proof, from Dishant Shah (Dishah3241/Erdos1007; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Unit-distance graphs of dimension four with nine edges (Erdos Problem 1007 extremal half) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Dishah3241/Erdos1007/blob/43f89415a6663848a1445effbda8b3abe77b052b/Erdos1007/Standalone/Mathlib/InlineErdos1007Proof.lean

module
public import Definitions.hex_80.hex_92.Def_Erdos1007_Standalone_Mathlib_InlineErdos1007
public import Definitions.hex_68.hex_04.Def_Erdos1007_Combinatorics_SimpleGraph_FiveVertices
public import Definitions.hex_de.hex_1d.Def_Erdos1007_Combinatorics_SimpleGraph_NineEdges
public import Definitions.hex_66.hex_bf.Def_Erdos1007_Combinatorics_SimpleGraph_SixVertices
public import Definitions.hex_ac.hex_4a.Def_Erdos1007_Geometry_CompleteBipartite
public import Definitions.hex_29.hex_60.Def_Erdos1007_Geometry_CompleteBipartiteLowerBound
public import Definitions.hex_2f.hex_b2.Def_Erdos1007_Geometry_CompleteMinusEdge
public import Definitions.hex_3a.hex_27.Def_Erdos1007_Geometry_FinLe
public import Definitions.hex_dd.hex_70.Def_Erdos1007_Geometry_LowDegree
public import Definitions.hex_33.hex_84.Def_Erdos1007_Geometry_Prism
public import Definitions.hex_f4.hex_c9.Def_Erdos1007_Geometry_UnitDistanceComap
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Cast.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Basic
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Order.Bounds.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
set_option autoImplicit false
@[expose] public section
public section
@[expose] section
namespace Erdos1007.Standalone.Mathlib.InlineErdos1007
open SimpleGraph
end Erdos1007.Standalone.Mathlib.InlineErdos1007


