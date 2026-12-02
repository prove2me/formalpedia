-- Prove2me | Definitions.hex_8d.hex_96.Def_Besicovitch_BPC_Basic
-- name    : Besicovitch_BPC_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:05:21.009073+00:00
-- url     : https://prove2.me/theorems/8d9660d3-67db-5b84-8dd0-df0573aece88
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/BPC/Basic.lean

module
public import Definitions.hex_63.hex_0a.Def_Besicovitch_BPC_Defs
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace Besicovitch
variable {X : Type*} [PseudoEMetricSpace X] {s t : Set X}
end Besicovitch


