-- Prove2me | Definitions.hex_cc.hex_d6.Def_SphericalTomaszewskiAll24_8BN9RJ
-- name    : SphericalTomaszewskiAll24_8BN9RJ
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T09:44:11.39065+00:00
-- url     : https://prove2.me/theorems/ccd608ea-e264-5b96-91c3-4763b8ee70a9
-- title:
--   Core Lean 4 Definitions for The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulan
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certification** (`ARR-2026-3SVNDQF5928BN9RJ`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/SphericalTomaszewskiAll24.lean` ([AIRR.SCIENCE record `ARR-2026-3SVNDQF5928BN9RJ`](https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "The Spherical Tomaszewski Theorem Across All Dimensions d = 6 through d = 24: Quartic Moment Minorants, Hadamard Cumulant Absorption, and Exact Rational Certifi", AIRR.SCIENCE record ARR-2026-3SVNDQF5928BN9RJ, https://airr.science/papers/ARR-2026-3SVNDQF5928BN9RJ/ — lean/SphericalTomaszewskiAll24.lean (definitions)

/-
  SphericalTomaszewskiAll24.lean
  Standalone zero-import Lean 4.36.0 formalization (-DwarningAsError=true,
  0 sorry, 0 Classical.choice) for:
    "The Spherical Tomaszewski Theorem Across Dimensions d = 6 through d = 24:
     Universal Quartic-Moment Minorants, Hadamard Cumulant Absorption, and
     Exact All-d Kluyver Obstructions"
-/

namespace SphericalTomaszewskiAll24

def elemSym2 : List Int → Int
  | [] => 0
  | x :: xs => x * xs.sum + elemSym2 xs

def elemSym3 : List Int → Int
  | [] => 0
  | x :: xs => x * elemSym2 xs + elemSym3 xs

def elemSym4 : List Int → Int
  | [] => 0
  | x :: xs => x * elemSym3 xs + elemSym4 xs

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + dotInt as bs

end SphericalTomaszewskiAll24


