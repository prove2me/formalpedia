-- Prove2me | solution 1 for RamanujanPetersson.EtFinite.noThinSec_of_hcZero
-- status  : ACCEPTED   (prove)
-- author  : @Nickrobbins95
-- created : 2026-12-09T13:13:46.603908+00:00
-- url     : https://prove2.me/submissions/ed8207a2-13f5-42cc-ac24-8e63132c6bd3

import Mathlib
import Definitions.hex_22.hex_c5.Def_RPLib_FX_EtFinite_004

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Limits
open RamanujanPetersson.EtSheaves RamanujanPetersson.EtCompact RamanujanPetersson.EtFinite

theorem solution
    {k : Type} [Field k] [IsAlgClosed k] {Λ : Type} [CommRing Λ] {U : Scheme.{0}}
    (j : U ⟶ P1 k) [IsOpenImmersion j] {B : Scheme.{0}} {f : U ⟶ B} [JacobsonSpace B]
    (c : Cpt f) (G : EtSh Λ U) (h : HcZero c G) :
    NoThinSec G := by
  exact noThinSec_of_hc j c G h
