-- Prove2me | Definitions.hex_05.hex_f3.Def_Prove2MeCubeCovering
-- name    : Prove2MeCubeCovering
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T04:49:10.324941+00:00
-- url     : https://prove2.me/theorems/05f39f35-c595-5427-9e22-a6cdece11acb
-- title:
--   Dall’Ara–Dumitrescu disjoint cube covering in every dimension — definitions
-- statement:
--   A closed cube with corner a and side s is the coordinatewise interval between a and the point obtained by adding s to every coordinate.
-- source:
--   Dall’Ara–Dumitrescu, arXiv:2604.17509v3, §7.2(6); survey Theorem 5.1 gives Ajtai’s planar input, https://arxiv.org/pdf/2604.17509v3

import Mathlib

namespace Prove2MeCubeCovering

abbrev Point (d : ℕ) := Fin d → ℝ

def cube {d : ℕ} (a : Point d) (s : ℝ) : Set (Point d) :=
  Set.Icc a (fun i => a i + s)

end Prove2MeCubeCovering


