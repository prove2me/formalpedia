-- Prove2me | Definitions.hex_3a.hex_cd.Def_Sublemma_Rem_mo_137884
-- name    : Sublemma_Rem_mo_137884
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:23:37.896987+00:00
-- url     : https://prove2.me/theorems/3acdb2af-2d06-52ac-9c4a-752a10544377
-- title:
--   Helpers for mo:137884
-- statement:
--   Lean definitions for A six-vertex diagonal projection of the cube.
--
--   Source: https://mathoverflow.net/questions/137884
-- source:
--   https://mathoverflow.net/questions/137884

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Point := ℤ × ℤ
abbrev Corner := Fin 2 × Fin 2 × Fin 2

def project (p : Corner) : Point :=
  ((p.1.val:ℤ)-p.2.2.val, (p.2.1.val:ℤ)-p.2.2.val)

def candidates : Finset Point :=
  {(1,0),(0,1),(1,1),(-1,0),(0,-1),(-1,-1)}

def images : Finset Point := Finset.univ.image project

def supports (u v : Point) : ℤ := u.1*v.1+u.2*v.2

def weights : Finset Point :=
  ({-2,-1,0,1,2} : Finset ℤ) ×ˢ ({-2,-1,0,1,2} : Finset ℤ)

end Problem


