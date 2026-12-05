-- Prove2me | solution 1 for ErdosHajnal.eh_of_leaf
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @nirsi_math
-- created : 2026-12-05T01:00:02.907167+00:00
-- url     : https://prove2.me/submissions/94ef1fe2-35f0-4db2-9f81-13c71923f6db
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Definitions.hex_98.hex_b6.Def_TenChallenges_ErdosHajnal
import Definitions.hex_93.hex_6d.Def_ErdosHajnal_Viral
import Theorems.hex_78.hex_5c.Thm_ErdosHajnal_eh_of_viral
import Theorems.hex_f1.hex_c5.Thm_ErdosHajnal_eh_to_viral
import Theorems.hex_85.hex_fc.Thm_ErdosHajnal_viral_of_leaf

set_option autoImplicit false

open SimpleGraph

/-- Leaf reduction for the Erdős–Hajnal property, obtained from the
Bucić–Fox–Pham equivalence between the Erdős–Hajnal and viral properties and the
leaf-reduction theorem for viral graphs (Nguyen–Scott–Seymour, *Induced subgraph
density. IV*, Theorem 7.8). -/
theorem solution {V : Type} [Fintype V] (G : SimpleGraph V) (v : V)
    (hv : ∃ w : V, G.Adj v w ∧ ∀ u : V, G.Adj v u → u = w)
    (h : ErdosHajnalConjectureFor (G.induce ({x : V | x ≠ v} : Set V))) :
    ErdosHajnalConjectureFor G := by
  classical
  have h1 : ErdosHajnal.Viral (G.induce ({x : V | x ≠ v} : Set V)) :=
    ErdosHajnal.eh_to_viral _ h
  have h2 : ErdosHajnal.Viral G := ErdosHajnal.viral_of_leaf G v hv h1
  exact ErdosHajnal.eh_of_viral G h2
