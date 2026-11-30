-- Prove2me | Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
-- name    : ChoosabilityLib_ErdosRubinTaylor
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T23:10:10.801132+00:00
-- url     : https://prove2.me/theorems/1c4d3529-ac5c-523a-9c64-052a341395dc
-- title:
--   Erdos Rubin Taylor
-- statement:
--   Definitions and structural lemmas for Erdos Rubin Taylor, from Juan Pablo Traverso Gianini (jtraverso/brooks; see pinned Apache-2.0 LICENSE and source headers)'s pinned Erdos-Rubin-Taylor degree-choosability, block-cut trees, and Brooks' theorem development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/ErdosRubinTaylor.lean

module
public import Mathlib
public import Definitions.hex_16.hex_92.Def_ChoosabilityLib_ERTChoosable
public import Definitions.hex_6c.hex_53.Def_ChoosabilityLib_ERTGallai
set_option autoImplicit true
@[expose] public section
@[expose] public section
open Finset SimpleGraph
namespace ErdosRubinTaylor
variable {V : Type*} [Fintype V]
end ErdosRubinTaylor


