-- Prove2me | Definitions.hex_46.hex_16.Def_SpectralRankLambda2Sharp_9EFB35
-- name    : SpectralRankLambda2Sharp_9EFB35
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T15:11:10.792024+00:00
-- url     : https://prove2.me/theorems/4616050e-6edc-50c2-b48e-6911e3219d7b
-- title:
--   Core Lean 4 Definitions for Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blo
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blowup Bounds, and Minimum-Order Counterexample (n = 66) to Duhamel-Cazenave Entries 631 & 642** (`ARR-2026-78FH04CDV39EFB35`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/SpectralRankLambda2Sharp.lean` ([AIRR.SCIENCE record `ARR-2026-78FH04CDV39EFB35`](https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Rank-vs-lambda_2 Spectral Dichotomy, Schur-Zero Bridged Turan Families for All Ranks r >= 4, Sharp P_4/P_5/Paw Blowup Bounds, and Minimum-Order Counterexa", AIRR.SCIENCE record ARR-2026-78FH04CDV39EFB35, https://airr.science/papers/ARR-2026-78FH04CDV39EFB35/ (DOI: 10.5281/zenodo.24731811) — lean/SpectralRankLambda2Sharp.lean (definitions)

/-
  Sweep #48 / Contribution #55 (OPP-2026-12-01-63):
  Exact Rank-vs-λ₂ Dichotomy (r ≤ 3 vs r ≥ 4), Schur-Zero Bridged Turán Families for
  All Ranks r ≥ 4, Exact Sharp Bounds λ₂(P₄[w]) ≤ n/6 and λ₂(P₅[w]) ≤ (n - w₂)/4,
  and Minimum-Order Counterexample (n = 66 sharp for λ₂ > 16; n = 69 sharp for λ₂ ≥ 17)
  to Duhamel–Cazenave Entries 631 & 642 (arXiv:2611.03879v1; sharpening LuminaBench n = 102).

  Pure Lean 4.36.0 core (0 imports, 0 sorry, 0 warnings, 0 Classical.choice).
-/

namespace SpectralRankLambda2

/-! ## 1. Rank ≤ 3 Sylvester/Trace Obstruction (`λ₂ < 0` on Every `K₃`-Blowup) -/

/-! ## 2. Exact `P₅` Root-Sandwich Negative-Square Identity & Sharp `λ₂ ≤ (n - w₂)/4` Bound -/

/-! ## 3. Exact `P₄` Sharp Bound `λ₂(P₄[w]) ≤ n/6` (Zero-Square-Root Pure Integer SOS) -/

/-! ## 3b. Exact Non-Bipartite `Paw` ($K_3 + e$) Sharp Bound `λ₂(Paw[w]) ≤ n/10` (Zero-Square-Root Pure Integer SOS) -/

/-! ## 4. Exact Minimum-Order Counterexamples (`n = 66` Sharp & `n = 69` Integer `λ₂ = 17`) -/

/-! ## 5. Schur-Zero Bridged Turán Scaling Laws (All Even & Odd Ranks `r ≥ 4`) -/

/-! ## 6. `[propext]`-Only `rfl` Explicit Matrix Certificates (`H₄, H₅, H₆, H₇, H₈`) -/

structure Z where
  p : Nat
  n : Nat

def zPos (k : Nat) : Z := ⟨k, 0⟩
def zNeg (k : Nat) : Z := ⟨0, k⟩
def zAdd (a b : Z) : Z := ⟨a.p + b.p, a.n + b.n⟩
def zMul (a b : Z) : Z := ⟨a.p * b.p + a.n * b.n, a.p * b.n + a.n * b.p⟩
def zEq (a b : Z) : Bool := a.p + b.n == b.p + a.n

def evenAdj (k i j : Nat) : Nat :=
  let b := 2 * k
  if i == j then 0
  else if Nat.blt i k && Nat.blt j k then 1
  else if Nat.ble k i && Nat.blt i b && Nat.ble k j && Nat.blt j b then 1
  else if i == b && ((Nat.blt j (k - 1)) || (Nat.ble k j && Nat.blt j (b - 1))) then 1
  else if j == b && ((Nat.blt i (k - 1)) || (Nat.ble k i && Nat.blt i (b - 1))) then 1
  else 0

def oddAdj (k i j : Nat) : Nat :=
  let b := 2 * k + 1
  if i == j then 0
  else if Nat.blt i k && Nat.blt j k then 1
  else if Nat.ble k i && Nat.blt i b && Nat.ble k j && Nat.blt j b then 1
  else if i == b && ((Nat.blt j (k - 1)) || (Nat.ble k j && Nat.blt j (b - 1))) then 1
  else if j == b && ((Nat.blt i (k - 1)) || (Nat.ble k i && Nat.blt i (b - 1))) then 1
  else 0

def checkEvenTuran (k a : Nat) : Bool :=
  let v := 2 * k + 1
  let b := 2 * k
  let nullZ (j : Nat) : Z :=
    if j == k - 1 || j == b - 1 then zPos 1 else if j == b then zNeg 1 else zPos 0
  let nullOk := (List.range v).all (fun i =>
    let s := (List.range v).foldl (fun acc j =>
      if evenAdj k i j == 1 then zAdd acc (nullZ j) else acc) (zPos 0)
    zEq s (zPos 0))
  let w (j : Nat) : Nat := if j == b then 1 else a
  let eigV (j : Nat) : Z := if Nat.blt j k then zPos 1 else if Nat.blt j b then zNeg 1 else zPos 0
  let lam := (k - 1) * a
  let eigOk := (List.range v).all (fun i =>
    let s := (List.range v).foldl (fun acc j =>
      if evenAdj k i j == 1 then zAdd acc (zMul (zPos (w j)) (eigV j)) else acc) (zPos 0)
    zEq s (zMul (zPos lam) (eigV i)))
  nullOk && eigOk

def checkOddTuran (k m : Nat) : Bool :=
  let v := 2 * k + 2
  let b := 2 * k + 1
  let nullZ (j : Nat) : Z :=
    if j == k - 1 || j == b - 1 then zPos 1 else if j == b then zNeg 1 else zPos 0
  let nullOk := (List.range v).all (fun i =>
    let s := (List.range v).foldl (fun acc j =>
      if oddAdj k i j == 1 then zAdd acc (nullZ j) else acc) (zPos 0)
    zEq s (zPos 0))
  let w (j : Nat) : Nat := if Nat.blt j k then k * m else if Nat.blt j b then (k - 1) * m else 1
  let eigV (j : Nat) : Z := if Nat.blt j k then zPos 1 else if Nat.blt j b then zNeg 1 else zPos 0
  let lam := k * (k - 1) * m
  let eigOk := (List.range v).all (fun i =>
    let s := (List.range v).foldl (fun acc j =>
      if oddAdj k i j == 1 then zAdd acc (zMul (zPos (w j)) (eigV j)) else acc) (zPos 0)
    zEq s (zMul (zPos lam) (eigV i)))
  nullOk && eigOk

end SpectralRankLambda2

-- Axiom audit on all 8 headline theorems (must contain ZERO Classical.choice!)


