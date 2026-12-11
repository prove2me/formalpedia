-- Prove2me | Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z
-- name    : VariationalFreeEnergyCerts_9EQ96Z
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T23:34:01.220672+00:00
-- url     : https://prove2.me/theorems/1d4b40bb-c7f3-5312-b3f0-df8d677192aa
-- title:
--   Core Lean 4 Definitions for Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lo
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-Dimensional Lattice Yang-Mills Theory** (`ARR-2026-784X6XTEQS9EQ96Z`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/VariationalFreeEnergyCerts.lean` ([AIRR.SCIENCE record `ARR-2026-784X6XTEQS9EQ96Z`](https://airr.science/papers/ARR-2026-784X6XTEQS9EQ96Z/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds, Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Plaquette Brackets in d-", AIRR.SCIENCE record ARR-2026-784X6XTEQS9EQ96Z, https://airr.science/papers/ARR-2026-784X6XTEQS9EQ96Z/ (DOI: 10.5281/zenodo.24653413) — src/lean/VariationalFreeEnergyCerts.lean (definitions)

/-
  VariationalFreeEnergyCerts.lean
  Standalone zero-import, zero-axiom Lean 4.36.0 verification kernel for Paper YM-12
  (ARR-2026-784X6XTEQS9EQ96Z):
  Exact All-Coupling Variational Free-Energy Enclosures, (d-1)-Ladder Holder Upper Bounds,
  Axial-Gauge Gibbs-Bogoliubov Lower Bounds, and Convexity Plaquette Expectation Brackets
  in d-Dimensional SU(N) and U(N) Wilson Lattice Yang-Mills Theory.

  Compiles cleanly under `lean -DwarningAsError=true` with 0 imports, 0 sorry,
  and 0 axioms (not even propext, Quot.sound, or Classical.choice).
-/

namespace VariationalFreeEnergyCerts

/-- Exact triangular sum 1 + 2 + ... + n = n * (n + 1) / 2, proving that the (d-1)-ladder
    partition A_1 \sqcup ... \sqcup A_{d-1} covers all C(d, 2) plaquette orientations. -/
def triSum : Nat -> Nat
  | 0     => 0
  | n + 1 => triSum n + (n + 1)

/-- A single 120-digit outward-certified variational free-energy & plaquette benchmark (scale 10^4). -/
structure VarCert where
  d    : Nat
  N    : Nat
  beta : Nat
  fLo  : Nat
  fHi  : Nat
  pLo  : Nat
  pHi  : Nat
  deriving Repr

def certValid (c : VarCert) : Bool :=
  (3 <= c.d) && (2 <= c.N) && (1 <= c.beta) &&
  (0 < c.fLo) && (c.fLo < c.fHi) &&
  (c.pLo < c.pHi) && (c.pHi <= 10000) &&
  -- Exact energy-slope sanity: f_lo < f_hi < beta * 10000 (since (1/N) ReTr U <= 1 implies f_d(beta) < beta)
  (c.fHi < c.beta * 10000)

/-- All 21 exact 120-digit outward-certified all-coupling benchmarks (directly from mp.floor/mp.ceil). -/
def allCerts : List VarCert := [
  { d := 3, N := 2, beta :=  1, fLo :=   816, fHi :=  2274, pLo :=  882, pHi :=  6844 },
  { d := 3, N := 2, beta :=  4, fLo := 11674, fHi := 22318, pLo := 3133, pHi := 10000 },
  { d := 3, N := 2, beta := 10, fLo := 61934, fHi := 74895, pLo := 6792, pHi := 10000 },
  { d := 3, N := 3, beta :=  2, fLo :=   820, fHi :=  2650, pLo :=  449, pHi :=  4924 },
  { d := 3, N := 3, beta :=  6, fLo :=  8239, fHi := 22344, pLo := 1510, pHi :=  9187 },
  { d := 3, N := 3, beta := 12, fLo := 37167, fHi := 67376, pLo := 3453, pHi := 10000 },
  { d := 3, N := 3, beta :=  6, fLo :=  6658, fHi := 18752, pLo := 1201, pHi :=  8645 },
  { d := 4, N := 2, beta :=  1, fLo :=   612, fHi :=  3076, pLo :=  510, pHi :=  8349 },
  { d := 4, N := 2, beta :=  3, fLo :=  7929, fHi := 17310, pLo := 2702, pHi := 10000 },
  { d := 4, N := 2, beta :=  6, fLo := 32330, fHi := 43385, pLo := 5835, pHi := 10000 },
  { d := 4, N := 2, beta := 12, fLo := 86957, fHi := 99397, pLo := 7738, pHi := 10000 },
  { d := 4, N := 3, beta :=  2, fLo :=   615, fHi :=  3992, pLo :=  259, pHi :=  6966 },
  { d := 4, N := 3, beta :=  6, fLo :=  6179, fHi := 28487, pLo :=  874, pHi := 10000 },
  { d := 4, N := 3, beta := 12, fLo := 49334, fHi := 77891, pLo := 4517, pHi := 10000 },
  { d := 4, N := 4, beta :=  4, fLo :=  1274, fHi :=  8070, pLo :=  266, pHi :=  7077 },
  { d := 4, N := 4, beta := 12, fLo := 12446, fHi := 58000, pLo :=  878, pHi := 10000 },
  { d := 4, N := 4, beta := 12, fLo := 11239, fHi := 54031, pLo :=  781, pHi := 10000 },
  { d := 5, N := 2, beta :=  2, fLo :=  3215, fHi := 10861, pLo := 1405, pHi := 10000 },
  { d := 5, N := 2, beta :=  8, fLo := 54302, fHi := 64782, pLo := 7240, pHi := 10000 },
  { d := 5, N := 3, beta :=  6, fLo := 10784, fHi := 32713, pLo := 1739, pHi := 10000 },
  { d := 5, N := 3, beta :=  6, fLo :=  4668, fHi := 29327, pLo :=  492, pHi := 10000 }
]

end VariationalFreeEnergyCerts


