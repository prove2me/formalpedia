-- Prove2me | Definitions.hex_4d.hex_a2.Def_ActionUniversalityCerts_9JHSCH
-- name    : ActionUniversalityCerts_9JHSCH
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T18:44:30.58223+00:00
-- url     : https://prove2.me/theorems/4da244d8-5101-5177-9f9b-c186b26ed98d
-- title:
--   Core Lean 4 Definitions for Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-Casimir Scaling, and Unique Crossing Couplings** (`ARR-2026-3A2NH636EK9JHSCH`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/ActionUniversalityCerts.lean` ([AIRR.SCIENCE record `ARR-2026-3A2NH636EK9JHSCH`](https://airr.science/papers/ARR-2026-3A2NH636EK9JHSCH/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in 2D SU(2) Lattice Yang-Mills Theory: Riccati Sub-Casimir Scaling, Weierstrass Super-C", AIRR.SCIENCE record ARR-2026-3A2NH636EK9JHSCH, https://airr.science/papers/ARR-2026-3A2NH636EK9JHSCH/ (DOI: 10.5281/zenodo.24651511) — src/lean/ActionUniversalityCerts.lean (definitions)

/-
  Standalone zero-import, zero-axiom Lean 4.36.0 mechanical verifier for YM-14:
  Exact All-Coupling Comparison of Wilson, Heat-Kernel, and Manton Actions in
  2D SU(2) Lattice Yang-Mills Theory (ARR-2026-3A2NH636EK9JHSCH).

  Zero imports, zero sorry, zero axioms (not even propext, Quot.sound, or
  Classical.choice). Verified with `lean -DwarningAsError=true`.
-/

namespace YmActionUniversality

-- Pure zero-axiom Nat arithmetic helpers

/-- Sum of odd cubes: sum_{k=0}^{N-1} (2k+1)^3 = N^2 * (2*N^2 - 1).
    Stated cleanly in subtraction-free form: (sumOddCubes N) + N^2 = 2 * N^4. -/
def sumOddCubes : Nat → Nat
  | 0 => 0
  | Nat.succ n => sumOddCubes n + (2 * n + 1) * (2 * n + 1) * (2 * n + 1)

/-- Comparison certificate record for a single (j, beta) point. -/
structure ComparisonRecord where
  id : Nat
  twoJ : Nat
  beta : Nat
  sMUbE6 : Nat
  sHKNum : Nat
  sHKDen : Nat
  sWLbE6 : Nat
  casNum : Nat
  casDen : Nat
  rWUbE6 : Nat
  rMLbE6 : Nat
  impLbE2 : Nat

def scaleE6 : Nat := 1000000

def checkComparison (r : ComparisonRecord) : Bool :=
  let s := scaleE6
  let n := r.twoJ + 1
  -- 1. Exact Heat-Kernel Casimir formula: 2j(j+1)/beta = twoJ*(twoJ+2) / (2*beta)
  let hkFormulaOk := decide (r.sHKNum = r.twoJ * (r.twoJ + 2) ∧ r.sHKDen = 2 * r.beta)
  -- 2. Strict string-tension hierarchy: sigma_M < sigma_HK < sigma_W
  let tensionOrderOk :=
    decide (r.sMUbE6 * r.sHKDen < r.sHKNum * s ∧ r.sHKNum * s < r.sWLbE6 * r.sHKDen)
  -- 3. Exact Casimir ratio formula and opposite-side bracketing for j >= 1 (twoJ >= 2)
  let casOk :=
    if r.twoJ ≥ 2 then
      decide (r.casNum = n * n - 1 ∧ r.casDen = 3) &&
      decide (r.rWUbE6 * r.casDen < r.casNum * s ∧ r.casNum * s < r.rMLbE6 * r.casDen) &&
      decide (1400 ≤ r.impLbE2)
    else
      decide (r.twoJ = 1)
  hkFormulaOk && tensionOrderOk && casOk

def allComparisons : List ComparisonRecord := [
  { id := 1, twoJ := 1, beta := 2, sMUbE6 := 629943, sHKNum := 3, sHKDen := 4, sWLbE6 := 836723, casNum := 3, casDen := 3, rWUbE6 := 1000000, rMLbE6 := 1000000, impLbE2 := 0 },
  { id := 2, twoJ := 1, beta := 4, sMUbE6 := 344071, sHKNum := 3, sHKDen := 8, sWLbE6 := 418478, casNum := 3, casDen := 3, rWUbE6 := 1000000, rMLbE6 := 1000000, impLbE2 := 0 },
  { id := 3, twoJ := 1, beta := 6, sMUbE6 := 236175, sHKNum := 3, sHKDen := 12, sWLbE6 := 270856, casNum := 3, casDen := 3, rWUbE6 := 1000000, rMLbE6 := 1000000, impLbE2 := 0 },
  { id := 4, twoJ := 1, beta := 10, sMUbE6 := 145009, sHKNum := 3, sHKDen := 20, sWLbE6 := 157607, casNum := 3, casDen := 3, rWUbE6 := 1000000, rMLbE6 := 1000000, impLbE2 := 0 },
  { id := 5, twoJ := 1, beta := 20, sMUbE6 := 73751, sHKNum := 3, sHKDen := 40, sWLbE6 := 76894, casNum := 3, casDen := 3, rWUbE6 := 1000000, rMLbE6 := 1000000, impLbE2 := 0 },
  { id := 6, twoJ := 1, beta := 50, sMUbE6 := 29801, sHKNum := 3, sHKDen := 100, sWLbE6 := 30301, casNum := 3, casDen := 3, rWUbE6 := 1000000, rMLbE6 := 1000000, impLbE2 := 0 },
  { id := 7, twoJ := 2, beta := 2, sMUbE6 := 1691089, sHKNum := 8, sHKDen := 4, sWLbE6 := 2011819, casNum := 8, casDen := 3, rWUbE6 := 2404402, rMLbE6 := 2684251, impLbE2 := 1430 },
  { id := 8, twoJ := 2, beta := 4, sMUbE6 := 918343, sHKNum := 8, sHKDen := 8, sWLbE6 := 1073082, casNum := 8, casDen := 3, rWUbE6 := 2564249, rMLbE6 := 2669055, impLbE2 := 4286 },
  { id := 9, twoJ := 2, beta := 6, sMUbE6 := 629968, sHKNum := 8, sHKDen := 12, sWLbE6 := 710260, casNum := 8, casDen := 3, rWUbE6 := 2622280, rMLbE6 := 2667375, impLbE2 := 6265 },
  { id := 10, twoJ := 2, beta := 10, sMUbE6 := 386711, sHKNum := 8, sHKDen := 20, sWLbE6 := 418055, casNum := 8, casDen := 3, rWUbE6 := 2652515, rMLbE6 := 2666818, impLbE2 := 9316 },
  { id := 11, twoJ := 2, beta := 20, sMUbE6 := 196670, sHKNum := 8, sHKDen := 40, sWLbE6 := 204809, casNum := 8, casDen := 3, rWUbE6 := 2663522, rMLbE6 := 2666685, impLbE2 := 16735 },
  { id := 12, twoJ := 2, beta := 50, sMUbE6 := 79467, sHKNum := 8, sHKDen := 100, sWLbE6 := 80789, casNum := 8, casDen := 3, rWUbE6 := 2666200, rMLbE6 := 2666667, impLbE2 := 39170 },
  { id := 13, twoJ := 3, beta := 4, sMUbE6 := 1723956, sHKNum := 15, sHKDen := 8, sWLbE6 := 1930206, casNum := 15, casDen := 3, rWUbE6 := 4612440, rMLbE6 := 5010476, impLbE2 := 3699 },
  { id := 14, twoJ := 3, beta := 6, sMUbE6 := 1181619, sHKNum := 15, sHKDen := 12, sWLbE6 := 1304861, casNum := 15, casDen := 3, rWUbE6 := 4817541, rMLbE6 := 5003150, impLbE2 := 5791 },
  { id := 15, twoJ := 3, beta := 10, sMUbE6 := 725141, sHKNum := 15, sHKDen := 20, sWLbE6 := 778291, casNum := 15, casDen := 3, rWUbE6 := 4938176, rMLbE6 := 5000680, impLbE2 := 9084 },
  { id := 16, twoJ := 3, beta := 20, sMUbE6 := 368759, sHKNum := 15, sHKDen := 40, sWLbE6 := 383390, casNum := 15, casDen := 3, rWUbE6 := 4985938, rMLbE6 := 5000084, impLbE2 := 16649 },
  { id := 17, twoJ := 3, beta := 50, sMUbE6 := 149001, sHKNum := 15, sHKDen := 100, sWLbE6 := 151443, casNum := 15, casDen := 3, rWUbE6 := 4997900, rMLbE6 := 5000005, impLbE2 := 39142 },
  { id := 18, twoJ := 4, beta := 6, sMUbE6 := 1891452, sHKNum := 24, sHKDen := 12, sWLbE6 := 2040971, casNum := 24, casDen := 3, rWUbE6 := 7535256, rMLbE6 := 8008688, impLbE2 := 5349 },
  { id := 19, twoJ := 4, beta := 10, sMUbE6 := 1160342, sHKNum := 24, sHKDen := 20, sWLbE6 := 1234521, casNum := 24, casDen := 3, rWUbE6 := 7832903, rMLbE6 := 8001894, impLbE2 := 8818 },
  { id := 20, twoJ := 4, beta := 20, sMUbE6 := 590022, sHKNum := 24, sHKDen := 40, sWLbE6 := 612150, casNum := 24, casDen := 3, rWUbE6 := 7960938, rMLbE6 := 8000236, impLbE2 := 16540 },
  { id := 21, twoJ := 4, beta := 50, sMUbE6 := 238401, sHKNum := 24, sHKDen := 100, sWLbE6 := 242233, casNum := 24, casDen := 3, rWUbE6 := 7994126, rMLbE6 := 8000015, impLbE2 := 39106 },
  { id := 22, twoJ := 5, beta := 10, sMUbE6 := 1692371, sHKNum := 35, sHKDen := 20, sWLbE6 := 1782508, casNum := 35, casDen := 3, rWUbE6 := 11309820, rMLbE6 := 11670848, impLbE2 := 8532 },
  { id := 23, twoJ := 5, beta := 20, sMUbE6 := 860462, sHKNum := 35, sHKDen := 40, sWLbE6 := 890488, casNum := 35, casDen := 3, rWUbE6 := 11580687, rMLbE6 := 11667190, impLbE2 := 16411 },
  { id := 24, twoJ := 5, beta := 50, sMUbE6 := 347668, sHKNum := 35, sHKDen := 100, sWLbE6 := 353121, casNum := 35, casDen := 3, rWUbE6 := 11653631, rMLbE6 := 11666700, impLbE2 := 39061 }
]

/-- Crossing certificate record for unique beta_*(j) on (0, inf). -/
structure CrossingRecord where
  twoJ : Nat
  betaLoE6 : Nat
  betaHiE6 : Nat
  riccatiUb : Nat
  gpLbE6 : Nat

def checkCrossing (c : CrossingRecord) : Bool :=
  -- Analytic Riccati upper threshold: beta_ub > a^2/3 + a with a = (2*twoJ + 1)/2
  -- Multiply by 12: 12 * riccatiUb > (2*twoJ + 1)^2 + 6*(2*twoJ + 1)
  let a2 := 2 * c.twoJ + 1
  decide (c.betaHiE6 = c.betaLoE6 + 1) &&
  decide (500000 < c.betaLoE6) &&
  decide (c.betaHiE6 < c.riccatiUb * scaleE6) &&
  decide (a2 * a2 + 6 * a2 < 12 * c.riccatiUb) &&
  decide (0 < c.gpLbE6)

def allCrossings : List CrossingRecord := [
  { twoJ := 1, betaLoE6 := 1166259, betaHiE6 := 1166260, riccatiUb := 3, gpLbE6 := 387876 },
  { twoJ := 2, betaLoE6 := 1943144, betaHiE6 := 1943145, riccatiUb := 5, gpLbE6 := 430656 },
  { twoJ := 3, betaLoE6 := 3031022, betaHiE6 := 3031023, riccatiUb := 8, gpLbE6 := 349599 },
  { twoJ := 4, betaLoE6 := 4485071, betaHiE6 := 4485072, riccatiUb := 12, gpLbE6 := 263217 },
  { twoJ := 5, betaLoE6 := 6300917, betaHiE6 := 6300918, riccatiUb := 16, gpLbE6 := 200212 },
  { twoJ := 6, betaLoE6 := 8460822, betaHiE6 := 8460823, riccatiUb := 21, gpLbE6 := 155829 }
]

def crossingsStrictlyIncreasing : List CrossingRecord → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a.betaHiE6 < b.betaLoE6) && crossingsStrictlyIncreasing (b :: rest)

end YmActionUniversality


