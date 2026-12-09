-- Prove2me | Definitions.hex_59.hex_a2.Def_ChamberDagSignCore_96DTVT
-- name    : ChamberDagSignCore_96DTVT
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-08T22:50:18.678944+00:00
-- url     : https://prove2.me/theorems/59a24a31-14c6-562c-bdde-d66bcc63950b
-- title:
--   Core Lean 4 Definitions for Machine-Checked Sign-Vector Kernel and Exact-Rational Certificates for Flag Targets, Quasipolyhedral Non-Attainment, Fra
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Sign-Vector Kernel and Exact-Rational Certificates for Flag Targets, Quasipolyhedral Non-Attainment, Frame Slices, and Acyclic Chamber DAGs** (`ARR-2026-422KRPSP0Q96DTVT`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ChamberDagSignCore.lean` ([AIRR.SCIENCE record `ARR-2026-422KRPSP0Q96DTVT`](https://airr.science/papers/ARR-2026-422KRPSP0Q96DTVT/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Sign-Vector Kernel and Exact-Rational Certificates for Flag Targets, Quasipolyhedral Non-Attainment, Frame Slices, and Acyclic Chamber DAGs", AIRR.SCIENCE record ARR-2026-422KRPSP0Q96DTVT, https://airr.science/papers/ARR-2026-422KRPSP0Q96DTVT/ (DOI: 10.5281/zenodo.24646515) â€” lean/ChamberDagSignCore.lean (definitions)

/-
  ARR-2026-422KRPSP0Q96DTVT v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Sign-Vector Flag-Target Counting (2^r - 1), Strict-Potential Acyclic
  Chamber DAGs, Half-Space Convexity, and Sign-Flip Strict Objective Ascent.
-/

namespace ChamberDagSignCore

/-! ## Section 1: Universal Objective-Monotone DAG Acyclicity -/

/-- A directed walk of length k in a digraph (V, E) from u to v. -/
inductive DirWalk {V : Type} (E : V → V → Prop) : Nat → V → V → Prop
  | nil (u : V) : DirWalk E 0 u u
  | cons {k : Nat} {u w v : V} (h : E u w) (rest : DirWalk E k w v) : DirWalk E (k + 1) u v

/-! ## Section 2: Exact Non-Empty Sign-Flip Target Count (2^r - 1) -/

/-- Count of all Boolean masks of length r (encoded recursively). -/
def maskCount : Nat → Nat
  | 0 => 1
  | r + 1 => 2 * maskCount r

/-- Sign flip of a sign vector s : Fin m -> Int on mask M : Fin m -> Bool. -/
def flipSigns {m : Nat} (s : Fin m → Int) (M : Fin m → Bool) (i : Fin m) : Int :=
  if M i then -s i else s i

/-! ## Section 3: Universal Half-Space Convexity & Strict Sign-Flip Objective Ascent -/

/-- Exact integer inner product over Fin d. -/
def dotFin : {d : Nat} → (Fin d → Int) → (Fin d → Int) → Int
  | 0, _, _ => 0
  | _ + 1, a, b => dotFin (fun i => a i.castSucc) (fun i => b i.castSucc) + a (Fin.last _) * b (Fin.last _)

end ChamberDagSignCore


