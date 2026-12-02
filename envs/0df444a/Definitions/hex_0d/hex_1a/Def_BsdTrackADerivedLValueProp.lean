-- Prove2me | Definitions.hex_0d.hex_1a.Def_BsdTrackADerivedLValueProp
-- name    : BsdTrackADerivedLValueProp
-- status  : Definition
-- author  : @rohanarun
-- created : 2026-12-02T04:21:58.219321+00:00
-- url     : https://prove2.me/theorems/0d1adcf2-6a89-5cc8-ba66-4ae8611e346b
-- title:
--   Analytic Rank One and Nonvanishing Derivative Condition
-- statement:
--   For derived L-value data over a commutative ring R, analytic rank one and nonvanishing L-series derivative imply norm-compatible Heegner points.

import Mathlib

structure DerivedLValueData (R : Type*) [CommRing R] where
  conductor : Nat
  discriminant : Int
  has_norm_compatible_points : Prop
  analytic_rank_one : Prop
  derivative_nonzero : Prop

def BsdTrackADerivedLValueProp {R : Type*} [CommRing R]
    (D : DerivedLValueData R) : Prop :=
  D.analytic_rank_one /\ D.derivative_nonzero ->
    D.has_norm_compatible_points


