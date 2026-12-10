-- Prove2me | Definitions.hex_32.hex_c8.Def_SpatialStringTensionCerts_9E8SKH
-- name    : SpatialStringTensionCerts_9E8SKH
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T18:04:41.857421+00:00
-- url     : https://prove2.me/theorems/32c83b86-05c7-5792-b43c-548dbef7a824
-- title:
--   Core Lean 4 Definitions for Exact Finite-Temperature Spatial String Tension Enclosures, All-beta_tau Z_N Column-Center Reduction, and Certified Area
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Finite-Temperature Spatial String Tension Enclosures, All-beta_tau Z_N Column-Center Reduction, and Certified Area-Law Survival in d-Dimensional SU(N) Lattice Yang-Mills Theory** (`ARR-2026-16A2T750539E8SKH`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SpatialStringTensionCerts.lean` ([AIRR.SCIENCE record `ARR-2026-16A2T750539E8SKH`](https://airr.science/papers/ARR-2026-16A2T750539E8SKH/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Finite-Temperature Spatial String Tension Enclosures, All-beta_tau Z_N Column-Center Reduction, and Certified Area-Law Survival in d-Dimensional SU(N) Lat", AIRR.SCIENCE record ARR-2026-16A2T750539E8SKH, https://airr.science/papers/ARR-2026-16A2T750539E8SKH/ (DOI: 10.5281/zenodo.24649787) — src/lean/SpatialStringTensionCerts.lean (definitions)

/-
  SpatialStringTensionCerts.lean
  Standalone zero-import, zero-axiom Lean 4.36.0 verification kernel for Paper YM-11
  (ARR-2026-16A2T750539E8SKH):
  Exact Finite-Temperature Spatial String Tension Enclosures, All-beta_tau Z_N
  Column-Center Reduction, Ginibre Domination, and Certified Area-Law Survival
  in the Deconfined Regime of d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory.

  Compiles cleanly under `lean -DwarningAsError=true` with 0 imports, 0 sorry,
  and 0 axioms (not even propext, Quot.sound, or Classical.choice).
-/

namespace SpatialStringTensionCerts

/-- Exact BFS child-slot count D(d_s) = 3 * (2 * d_s - 3) for d_s = d - 1 >= 3. -/
def bfsSlots (ds : Nat) : Nat := 3 * (2 * ds - 3)

/-- Exact closed-surface minimum plaquette count in Z^{d_s} (d_s >= 3): 6 (the 3-cube). -/
def minClosedSurface : Nat := 6

/-- A single 120-digit outward-certified spatial string tension benchmark (scaled by 10^4). -/
structure SpatialCert where
  d : Nat
  N : Nat
  k : Nat
  Nt : Nat
  sigmaLoE4 : Nat
  deriving Repr

def certValid (c : SpatialCert) : Bool :=
  (3 <= c.d) && (2 <= c.N) && (1 <= c.k) && (2 * c.k <= c.N) && (1 <= c.Nt) && (0 < c.sigmaLoE4)

/-- All 24 exact 120-digit outward-certified all-beta_tau spatial string tension benchmarks. -/
def allCerts : List SpatialCert := [
  { d := 3, N := 2, k := 1, Nt := 1, sigmaLoE4 :=  7719 },
  { d := 3, N := 2, k := 1, Nt := 2, sigmaLoE4 :=  2723 },
  { d := 3, N := 2, k := 1, Nt := 2, sigmaLoE4 :=   366 },
  { d := 3, N := 2, k := 1, Nt := 4, sigmaLoE4 :=    49 },
  { d := 3, N := 3, k := 1, Nt := 2, sigmaLoE4 := 12945 },
  { d := 3, N := 3, k := 1, Nt := 2, sigmaLoE4 :=   512 },
  { d := 3, N := 4, k := 1, Nt := 2, sigmaLoE4 := 14062 },
  { d := 3, N := 4, k := 2, Nt := 2, sigmaLoE4 := 28130 },
  { d := 3, N := 6, k := 1, Nt := 4, sigmaLoE4 := 14167 },
  { d := 3, N := 6, k := 2, Nt := 4, sigmaLoE4 := 35013 },
  { d := 3, N := 6, k := 3, Nt := 4, sigmaLoE4 := 53034 },
  { d := 3, N := 6, k := 1, Nt := 4, sigmaLoE4 :=  3521 },
  { d := 4, N := 2, k := 1, Nt := 1, sigmaLoE4 := 14657 },
  { d := 4, N := 2, k := 1, Nt := 2, sigmaLoE4 :=  7726 },
  { d := 4, N := 2, k := 1, Nt := 4, sigmaLoE4 :=   799 },
  { d := 4, N := 3, k := 1, Nt := 1, sigmaLoE4 := 14131 },
  { d := 4, N := 3, k := 1, Nt := 2, sigmaLoE4 :=  7175 },
  { d := 4, N := 4, k := 1, Nt := 2, sigmaLoE4 := 10102 },
  { d := 4, N := 4, k := 2, Nt := 2, sigmaLoE4 := 20204 },
  { d := 4, N := 6, k := 1, Nt := 4, sigmaLoE4 := 11925 },
  { d := 4, N := 6, k := 3, Nt := 4, sigmaLoE4 := 35776 },
  { d := 5, N := 2, k := 1, Nt := 1, sigmaLoE4 :=  9312 },
  { d := 5, N := 2, k := 1, Nt := 2, sigmaLoE4 :=  2382 },
  { d := 5, N := 3, k := 1, Nt := 2, sigmaLoE4 :=  8787 }
]

end SpatialStringTensionCerts


