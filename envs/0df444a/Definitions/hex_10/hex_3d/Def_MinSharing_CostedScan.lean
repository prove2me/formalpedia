-- Prove2me | Definitions.hex_10.hex_3d.Def_MinSharing_CostedScan
-- name    : MinSharing_CostedScan
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-12T01:18:07.349067+00:00
-- url     : https://prove2.me/theorems/103d70a9-a835-54b9-ac47-bbe7a95a9381
-- title:
--   A finite-register scan calculus with explicit operation bounds
-- statement:
--   For a family of inputs indexed by $X$, a source supplies read-only cells at natural addresses and external real registers. A derivation of $\mathrm{Can}(S,T,f)$ specifies a scalar computation with cost $O(1+T(x))$. The rules allow exact arithmetic, tests, walking an input pointer, reindexing, and simultaneous iteration of a fixed tuple of real registers. If initialization costs $O(1+T)$ and each body costs $O(1+U)$, the bound for $N$ iterations is
--   $$O(1+T+N(1+U)).$$
--
--   This auxiliary language isolates the cost of repeated scans of the valuation matrix in the proof of Theorem 3.6(a). It is designed for compilation to the published real pointer RAM.
-- source:
--   Auxiliary formalization for Sandomirskiy and Segal-Halevi, Efficient Fair Division with Minimal Sharing, https://arxiv.org/pdf/1908.01669v3, Theorem 3.6(a), p.14, and Lemmas 3.8–3.9, pp.16–18. Machine model of Smale, Mathematical Problems for the Next Century, Problem 9, 1998, as formalized by SmaleNinth_RealRAM on Prove2Me.

import Mathlib.Data.Real.Basic

/-!
# Bounded numerical scans

Auxiliary language for the finite-register computations in Sandomirskiy and
Segal-Halevi, arXiv:1908.01669v3, pp.14–18. It uses read-only, nonnegative
addresses of the real RAM of Smale's Problem 9. A scan iterates a fixed finite
tuple of reals, with a computed trip count. The cost of direct input access
includes walking a pointer from zero. A cost function T denotes O(1+T).
-/
set_option autoImplicit false
namespace MinSharing.Scan

/-- A family of machine inputs indexed by X, with real parameters indexed by L. -/
structure Source (X L : Type) where
  mem : X → ℕ → ℝ
  par : X → L → ℝ

/-- The domain of the body of a scan. -/
abbrev Frame {X : Type} (N : X → ℕ) := Σ x, Fin (N x)

/-- The additional parameters are the current index (none) and tuple (some j). -/
def Source.enter {X L : Type} {d : ℕ} (S : Source X L)
    (N : X → ℕ) (u : X → ℕ → Fin d → ℝ) : Source (Frame N) (L ⊕ Option (Fin d)) where
  mem p := S.mem p.1
  par p := Sum.elim (S.par p.1) (fun
    | none => (p.2.val : ℝ)
    | some j => u p.1 p.2.val j)

/-- Costed scalar computations. The scan rule gives access at iteration i only to
the finite registers holding the previous summary and index, in addition to
the original parameters and input. All components are evaluated simultaneously.
Variable and input reindexing cannot introduce any extra input information. -/
inductive Can : {X L : Type} → Source X L → (X → ℕ) → (X → ℝ) → Prop where
  | const {X L : Type} {S : Source X L} {T : X → ℕ} (c : ℝ) :
      Can S T (fun _ => c)
  | par {X L : Type} {S : Source X L} {T : X → ℕ} (i : L) :
      Can S T (fun x => S.par x i)
  | add {X L : Type} {S : Source X L} {T : X → ℕ} {a b : X → ℝ}
      (ha : Can S T a) (hb : Can S T b) : Can S T (fun x => a x + b x)
  | sub {X L : Type} {S : Source X L} {T : X → ℕ} {a b : X → ℝ}
      (ha : Can S T a) (hb : Can S T b) : Can S T (fun x => a x - b x)
  | mul {X L : Type} {S : Source X L} {T : X → ℕ} {a b : X → ℝ}
      (ha : Can S T a) (hb : Can S T b) : Can S T (fun x => a x * b x)
  | div {X L : Type} {S : Source X L} {T : X → ℕ} {a b : X → ℝ}
      (ha : Can S T a) (hb : Can S T b) : Can S T (fun x => a x / b x)
  | branch {X L : Type} {S : Source X L} {T : X → ℕ} {a b c : X → ℝ}
      (ha : Can S T a) (hb : Can S T b) (hc : Can S T c) :
      Can S T (fun x => if a x ≤ 0 then b x else c x)
  | read {X L : Type} {S : Source X L} {T : X → ℕ} {j : X → ℕ}
      (hj : Can S T (fun x => (j x : ℝ))) (cost : ∀ x, j x ≤ T x) :
      Can S T (fun x => S.mem x (j x))
  | bound {X L : Type} {S : Source X L} {T U : X → ℕ} {a : X → ℝ}
      (ha : Can S T a) (k : ℕ) (h : ∀ x, T x ≤ k * (U x + 1)) : Can S U a
  | pull {X L Y I : Type} {S : Source X L} {T : X → ℕ} {a : X → ℝ}
      {Q : Source Y I} (ha : Can S T a) (p : Y → X) (q : L → I)
      (hm : ∀ y, Q.mem y = S.mem (p y))
      (hv : ∀ y i, Q.par y (q i) = S.par (p y) i) :
      Can Q (fun y => T (p y)) (fun y => a (p y))
  | scan {X L : Type} {S : Source X L} {T U : X → ℕ} {N : X → ℕ}
      {d : ℕ} (u : X → ℕ → Fin d → ℝ) (j : Fin d)
      (hn : Can S T (fun x => (N x : ℝ)))
      (hi : ∀ i, Can S T (fun x => u x 0 i))
      (hs : ∀ i, Can (S.enter N u) (fun p => U p.1)
        (fun p => u p.1 (p.2.val + 1) i)) :
      Can S (fun x => T x + N x * (U x + 1)) (fun x => u x (N x) j)

end MinSharing.Scan


