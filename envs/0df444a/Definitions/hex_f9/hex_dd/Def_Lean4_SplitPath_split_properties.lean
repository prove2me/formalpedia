-- Prove2me | Definitions.hex_f9.hex_dd.Def_Lean4_SplitPath_split_properties
-- name    : Lean4_SplitPath_split_properties
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:24:02.438462+00:00
-- url     : https://prove2.me/theorems/f9dd0efd-7674-56bc-8b50-76a334992e34
-- title:
--   split properties
-- statement:
--   Definitions and structural lemmas for split properties, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/SplitPath/split_properties.lean

import Definitions.hex_43.hex_b8.Def_Lean4_SplitPath_split_dipath
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
import Definitions.hex_af.hex_80.Def_Lean4_fraction_equalities
set_option autoImplicit true
open scoped unitInterval
open SplitDipath Set
noncomputable section
universe u
variable {X : Type u} [DirectedSpace X] {x₀ x₁ : X}
namespace SplitProperties
variable {x₂ : X}
namespace AuxEqualities
end AuxEqualities
open AuxEqualities
end SplitProperties


