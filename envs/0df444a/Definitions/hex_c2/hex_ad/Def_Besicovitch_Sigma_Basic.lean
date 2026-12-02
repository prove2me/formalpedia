-- Prove2me | Definitions.hex_c2.hex_ad.Def_Besicovitch_Sigma_Basic
-- name    : Besicovitch_Sigma_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:10:49.443243+00:00
-- url     : https://prove2.me/theorems/c2ad9de7-26af-5537-8f5a-73195dd7a5e4
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Sigma/Basic.lean

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped ENNReal MeasureTheory
namespace Besicovitch
variable (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
end Besicovitch


