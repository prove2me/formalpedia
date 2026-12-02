-- Prove2me | solution 1 for Besicovitch.RationalInterval.add_contains
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:14:06.457117+00:00
-- url     : https://prove2.me/submissions/317a2402-f399-4d9e-a730-d1c5bdd926a0

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Definitions.hex_29.hex_43.Def_Besicovitch_Certificates_RationalInterval

set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch
open Besicovitch.RationalInterval
namespace Besicovitch.RationalInterval
theorem _root_.solution {I J : RationalInterval} {x y : ℝ}
    (hx : I.Contains x) (hy : J.Contains y) : (I.add J).Contains (x + y) := by
  constructor <;> norm_num [Contains, add] at hx hy ⊢ <;> linarith
end Besicovitch.RationalInterval
