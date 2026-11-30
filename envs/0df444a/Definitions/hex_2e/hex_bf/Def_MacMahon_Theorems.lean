-- Prove2me | Definitions.hex_2e.hex_bf.Def_MacMahon_Theorems
-- name    : MacMahon_Theorems
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:43:54.30324+00:00
-- url     : https://prove2.me/theorems/2ebfb6da-7755-5408-b953-f658c60791b3
-- title:
--   Theorems
-- statement:
--   Definitions and structural lemmas for Theorems, from Jason Davies (jasondavies/macmahon-min-universal-sets; see pinned Apache-2.0 LICENSE and source headers)'s pinned The ten minimum universal sets of MacMahon cubes development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Theorems.lean

module
public import Definitions.hex_33.hex_24.Def_MacMahon_Arithmetic
public import Definitions.hex_4a.hex_3c.Def_MacMahon_Classification
public import Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
public import Definitions.hex_ba.hex_c8.Def_MacMahon_Geometry
public import Definitions.hex_5b.hex_40.Def_MacMahon_Witness
public import Theorems.hex_27.hex_84.Thm_MacMahon_classify_degree_two
public import Theorems.hex_73.hex_1c.Thm_MacMahon_cols_two
public import Theorems.hex_1c.hex_39.Thm_MacMahon_reverse_bound
public import Theorems.hex_bb.hex_59.Thm_MacMahon_rows_two
public import Theorems.hex_33.hex_25.Thm_MacMahon_symmetric_of_degree_two
public import Theorems.hex_11.hex_ea.Thm_MacMahon_universal_partition_cover
public import Theorems.hex_96.hex_dd.Thm_MacMahon_winner_properties
public import Theorems.hex_b3.hex_57.Thm_MacMahon_winner_universal
public import Theorems.hex_e3.hex_34.Thm_MacMahon_winners_distinct

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MacMahon
theorem classification (a : Inventory) (hz : DiagonalZero a) (ht : total a = 12) :
    Universal a ↔ ∃ b : Fin 10, a = winner b := by
  constructor
  · intro h
    have hr := rows_two a hz h ht
    have hc := cols_two a hz h ht
    have hs := symmetric_of_degree_two a hr hc (reverse_bound a hz h ht)
    exact classify_degree_two a hz hr hs (universal_partition_cover a h)
  · rintro ⟨b,rfl⟩
    exact winner_universal b
abbrev MinimumInventory := {a : Inventory // DiagonalZero a ∧ total a = 12 ∧ Universal a}
def minimumMap (b : Fin 10) : MinimumInventory :=
  ⟨winner b, (winner_properties b).1, (winner_properties b).2.1, winner_universal b⟩
noncomputable def minimumEquiv : Fin 10 ≃ MinimumInventory :=
  Equiv.ofBijective minimumMap ⟨by
    intro b c h
    exact winners_distinct (congrArg Subtype.val h), by
    rintro ⟨a,hz,ht,hu⟩
    obtain ⟨b,hb⟩ := (classification a hz ht).mp hu
    exact ⟨b, Subtype.ext hb.symm⟩⟩
abbrev MinimumPhysicalInventory :=
  {a : Inventory // DiagonalZero a ∧ total a = 12 ∧ PhysicalUniversal a}
end MacMahon


