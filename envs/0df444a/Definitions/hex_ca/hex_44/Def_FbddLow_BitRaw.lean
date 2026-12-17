-- Prove2me | Definitions.hex_ca.hex_44.Def_FbddLow_BitRaw
-- name    : FbddLow_BitRaw
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T03:44:42.881374+00:00
-- url     : https://prove2.me/theorems/ca44ca69-3c33-596d-b40e-c1ef7f2f44bb
-- title:
--   Finset-free raw encoded DAG payload
-- statement:
--   Defines a runtime DAG payload consisting only of a root Fin index and an array of SparseBDD operations, omitting the live-set Finsets. It also projects an ArrayEncodedDag to this root-and-operation payload; the source invariant is not stored in the raw structure.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_28.hex_6f.Def_FbddLow_BitNodeDecode

@[expose] public section

namespace FbddLow

/-- Runtime DAG payload: the live-set invariant is checked from raw bits and
need not be materialized as a `Finset` in the witness-search input. -/
structure RawEncodedDag (n s : ℕ) where
  root : Fin s
  opData : Array (SparseBDD.Op n s)

def ArrayEncodedDag.toRaw {n s : ℕ} (E : ArrayEncodedDag n s) : RawEncodedDag n s :=
  ⟨E.root, E.opData⟩

end FbddLow


