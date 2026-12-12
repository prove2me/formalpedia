-- Prove2me | Definitions.hex_7e.hex_15.Def_SpectralSidonCore_811SFS
-- name    : SpectralSidonCore_811SFS
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T06:04:15.937085+00:00
-- url     : https://prove2.me/theorems/7e15044e-4a2a-56bc-b585-b0f3902305da
-- title:
--   Core Lean 4 Definitions for Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithm
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions** (`ARR-2026-08GAV9156R811SFS`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `src/lean/SpectralSidonCore.lean` ([AIRR.SCIENCE record `ARR-2026-08GAV9156R811SFS`](https://airr.science/papers/ARR-2026-08GAV9156R811SFS/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Spectral Sidon Sets in Matrix Algebras: Non-Commutative Packing Advantages, Hierarchical Hessenberg Decoding, and Arithmetic Obstructions", AIRR.SCIENCE record ARR-2026-08GAV9156R811SFS, https://airr.science/papers/ARR-2026-08GAV9156R811SFS/ (DOI: 10.5281/zenodo.24641974) — src/lean/SpectralSidonCore.lean (definitions)

/-
  SpectralSidonCore.lean
  Focused constructive Lean 4.36.0 formalization of the algebraic, combinatorial,
  and finite-field core of the theory of Spectral Sidon Sets in Matrix Algebras.
  Zero sorry, zero grind, zero custom axioms, compiled with -DwarningAsError=true.
-/

namespace SpectralSidonCore

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

/-- Helper for finite-field Sym_2(F_q) strong Spectral Sidon certification. -/
def sym2PairSig (q : Nat) (a b : Nat × Nat × Nat) : Nat × Nat :=
  let t := (a.1 + b.1) % q
  let dx := (a.2.1 + b.2.1) % q
  let dy := (a.2.2 + b.2.2) % q
  (t, (dx * dx + dy * dy) % q)

def allPairsDistinctSym2 (q : Nat) (S : List (Nat × Nat × Nat)) : Bool :=
  let n := S.length
  let pairs := (List.range n).flatMap fun i =>
    (List.range (n - i)).map fun off =>
      let j := i + off
      sym2PairSig q (S.getD i (0, 0, 0)) (S.getD j (0, 0, 0))
  pairs.eraseDups.length == pairs.length

/-- Helper for finite-field Sym_3(F_q) strong Spectral Sidon certification. -/
def sym3PairSig (q : Nat) (u v : List Nat) : Nat × Nat × Nat :=
  let a := (u.getD 0 0 + v.getD 0 0) % q
  let b := (u.getD 1 0 + v.getD 1 0) % q
  let c := (u.getD 2 0 + v.getD 2 0) % q
  let e := (u.getD 3 0 + v.getD 3 0) % q
  let f := (u.getD 4 0 + v.getD 4 0) % q
  let i := (u.getD 5 0 + v.getD 5 0) % q
  let c1 := (a + e + i) % q
  let c2 := (a * e + a * i + e * i + 3 * q * q - b * b - c * c - f * f) % q
  let pos := a * e * i + 2 * b * c * f
  let neg := a * f * f + e * c * c + i * b * b
  let c3 := (pos + 3 * q * q * q - neg) % q
  (c1, c2, c3)

def allPairsDistinctSym3 (q : Nat) (S : List (List Nat)) : Bool :=
  let n := S.length
  let pairs := (List.range n).flatMap fun i =>
    (List.range (n - i)).map fun off =>
      let j := i + off
      sym3PairSig q (S.getD i []) (S.getD j [])
  pairs.eraseDups.length == pairs.length

end SpectralSidonCore


