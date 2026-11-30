-- Prove2me | Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
-- name    : Scott1980_Neighborhood_Exercise624
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:15:54.15755+00:00
-- url     : https://prove2.me/theorems/f6815901-4cd1-53b8-862d-92d578236a6a
-- title:
--   Exercise624
-- statement:
--   Definitions and structural lemmas for Exercise624, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
namespace Exercise624
def gTok (p q : Set Str) : Set Str := insert ([] : Str) (embBit false p ∪ embBit true q)
def fTok (p q : Set Str) : Set Str := gTok p (gTok p q)
def pIter : ℕ → Set Str × Set Str
  | 0 => ({([] : Str)}, {([] : Str)})
  | n + 1 => (fTok (pIter n).1 (pIter n).2, gTok (pIter n).1 (pIter n).2)
def GammaD : Set Str := ⋃ n, (pIter n).1
def GammaE : Set Str := ⋃ n, (pIter n).2
theorem nil_mem_GammaD : ([] : Str) ∈ GammaD := Set.mem_iUnion.mpr ⟨0, rfl⟩
theorem nil_mem_GammaE : ([] : Str) ∈ GammaE := Set.mem_iUnion.mpr ⟨0, rfl⟩
def Dsol : ScottSys := singletonSys GammaD ⟨[], nil_mem_GammaD⟩
def Esol : ScottSys := singletonSys GammaE ⟨[], nil_mem_GammaE⟩
def Fsol (D E : ScottSys) : ScottSys := D.sum (D.prod E)
def Gsol (D E : ScottSys) : ScottSys := D.sum E
end Exercise624
end Scott1980.Neighborhood


