-- Prove2me | Definitions.hex_ba.hex_5b.Def_Brooks_Solution
-- name    : Brooks_Solution
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:23:31.186486+00:00
-- url     : https://prove2.me/theorems/ba5ba1ea-3cca-5aa5-b578-64e50630f6e4
-- title:
--   Solution
-- statement:
--   Definitions and structural lemmas for Solution, from Juan Pablo Traverso Gianini (jtraverso/brooks; see pinned Apache-2.0 LICENSE and source headers)'s pinned Erdos-Rubin-Taylor degree-choosability, block-cut trees, and Brooks' theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/Solution.lean

module
public import Mathlib
public import Definitions.hex_3a.hex_ad.Def_BrooksLib_Brooks
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
set_option autoImplicit true
@[expose] public section
@[expose] public section
open SimpleGraph
namespace BrooksColouring
variable {V : Type*}
end BrooksColouring
namespace BlockStructure
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
end BlockStructure
namespace DegreeChoosability
open GraphBlocks
variable {V : Type*} [Fintype V]
end DegreeChoosability


