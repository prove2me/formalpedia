-- Prove2me | Definitions.hex_71.hex_53.Def_LinearSwapRegretCore_9FGTXD
-- name    : LinearSwapRegretCore_9FGTXD
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-09T06:52:21.834009+00:00
-- url     : https://prove2.me/theorems/71539b45-4218-5189-aec9-f6ab19259b3f
-- title:
--   Core Lean 4 Definitions for Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Line
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games** (`ARR-2026-5G4EGTRH2N9FGTXD`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/LinearSwapRegretCore.lean` ([AIRR.SCIENCE record `ARR-2026-5G4EGTRH2N9FGTXD`](https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Adjugate Perron, Treeplex Stability, and UTC Separation Certificates for Sub-Sqrt(T) Linear Swap Regret in Polyhedral Games", AIRR.SCIENCE record ARR-2026-5G4EGTRH2N9FGTXD, https://airr.science/papers/ARR-2026-5G4EGTRH2N9FGTXD/ (DOI: 10.5281/zenodo.24646550) â€” lean/LinearSwapRegretCore.lean (definitions)

/-
  ARR-2026-5G4EGTRH2N9FGTXD v2 — Standalone Zero-Import Lean 4.36.0 Mechanization
  Universal Arbitrary-Player Cauchy-Schwarz & Lemma 3 Path-Length Bridge,
  Theorem 4 Self-Play Energy Cancellation (4x Margin), Exact 2x2 Adjugate Perron Fixed Point,
  and Universal Appendix-G Sensitivity & Exact Rational Mercator Bounds.
-/

namespace LinearSwapRegretCore

/-! ## Section 1: Universal Path-Length Bridge & Arbitrary-Player Cauchy-Schwarz -/

def sumFin : {n : Nat} → (Fin n → Int) → Int
  | 0, _ => 0
  | _ + 1, f => sumFin (fun i => f i.castSucc) + f (Fin.last _)

/-! ## Section 2: Universal Theorem 4 Self-Play Energy Cancellation (4x Margin) -/

/-! ## Section 3: Universal Exact 2x2 Column-Stochastic Adjugate Perron Fixed Point -/

/-! ## Section 4: Universal Appendix-G Sensitivity & Exact Rational Mercator Bounds -/

end LinearSwapRegretCore


