-- Prove2me | Definitions.hex_8a.hex_38.Def_MacMahon_Colourings
-- name    : MacMahon_Colourings
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T22:38:13.811837+00:00
-- url     : https://prove2.me/theorems/8a38f5ab-d8b5-5a0c-9206-f9168e3341fb
-- title:
--   Colourings
-- statement:
--   Definitions and structural lemmas for Colourings, from Jason Davies (jasondavies/macmahon-min-universal-sets; see pinned Apache-2.0 LICENSE and source headers)'s pinned The ten minimum universal sets of MacMahon cubes development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jasondavies/macmahon-min-universal-sets/blob/d8856c97e43e6fa66383c81b8ac4f5bd1c285bc8/MacMahon/Colourings.lean

module
public import Definitions.hex_50.hex_aa.Def_MacMahon_Rotations
public import Theorems.hex_99.hex_3f.Thm_MacMahon_face_colours_valid
public import Theorems.hex_09.hex_7a.Thm_MacMahon_rotations_bijective

set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace MacMahon
abbrev NonzeroColour := {c : Fin 7 // c ≠ 0}
def colourEquiv : Fin 6 ≃ NonzeroColour where
  toFun i := ⟨i.succ, i.succ_ne_zero⟩
  invFun c := c.val.pred c.property
  left_inv i := Fin.pred_succ i
  right_inv c := Subtype.ext (Fin.succ_pred c.val c.property)
abbrev Colouring := Fin 6 ≃ NonzeroColour
abbrev Variety := {p : Pair // p.1 ≠ p.2}
noncomputable def orientedColouring (p : Variety × Fin 24) : Colouring :=
  Equiv.ofBijective
    (fun f => ⟨faceColours p.1.val.1 p.1.val.2 (rotations p.2 f),
      (face_colours_valid _ _ p.1.property).2 _⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
      intro f g h
      exact (rotations_bijective p.2).1
        ((face_colours_valid _ _ p.1.property).1 (congrArg Subtype.val h)),
      Fintype.card_congr colourEquiv⟩)
end MacMahon


