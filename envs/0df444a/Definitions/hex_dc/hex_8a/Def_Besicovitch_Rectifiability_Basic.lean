-- Prove2me | Definitions.hex_dc.hex_8a.Def_Besicovitch_Rectifiability_Basic
-- name    : Besicovitch_Rectifiability_Basic
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:07:13.298792+00:00
-- url     : https://prove2.me/theorems/dc8a3e26-ed49-583d-8bcd-5f096d36f08c
-- title:
--   Basic
-- statement:
--   Definitions and structural lemmas for Basic, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Rectifiability/Basic.lean

module
public import Definitions.hex_da.hex_fa.Def_Besicovitch_Statement
public import Mathlib.Data.Nat.Pairing
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
open MeasureTheory Set
open scoped MeasureTheory NNReal
namespace Besicovitch
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
def IsPurelyOneUnrectifiable (s : Set X) : Prop :=
  ∀ t, IsCountablyOneRectifiable t → μH[1] (s ∩ t) = 0
end Besicovitch


