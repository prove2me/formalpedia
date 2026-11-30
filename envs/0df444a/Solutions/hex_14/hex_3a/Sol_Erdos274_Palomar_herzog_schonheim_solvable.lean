-- Prove2me | solution 1 for Erdos274.Palomar.herzog_schonheim_solvable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:43:19.028379+00:00
-- url     : https://prove2.me/submissions/70559505-e504-45e9-9552-287537e56fa5

module
public import Definitions.hex_0a.hex_32.Def_Erdos274_KnownCases_Solvable
public import Definitions.hex_dc.hex_93.Def_Erdos274_Solution
public import Theorems.hex_c6.hex_11.Thm_Erdos274_erdos_274_variants_solvable
public import Theorems.hex_77.hex_66.Thm_Erdos274_herzog_schonheim_variants_solvable


set_option autoImplicit true
@[expose] public section
public section
open scoped Pointwise Cardinal
open Erdos274 Erdos274.Palomar
namespace Erdos274.Palomar
theorem _root_.solution {G : Type*} [Group G]
    [Group.IsSolvable G] (hG : 1 < ENat.card G) {ι : Type*} [Fintype ι]
    (hι : 1 < Fintype.card ι) (P : Group.ExactCovering G ι) :
    ∃ i j, i ≠ j ∧ (P.parts i).index = (P.parts j).index :=
  Erdos274.herzog_schonheim.variants.solvable hG hι P
end Erdos274.Palomar
