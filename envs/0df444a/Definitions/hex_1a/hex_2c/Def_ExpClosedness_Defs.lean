-- Prove2me | Definitions.hex_1a.hex_2c.Def_ExpClosedness_Defs
-- name    : ExpClosedness_Defs
-- status  : Definition
-- author  : @LG
-- created : 2026-12-18T20:20:18.500981+00:00
-- url     : https://prove2.me/theorems/1a2c3919-7db1-5ed5-8e56-3dfd381c78ba
-- title:
--   Free/rotund ideals and the monomial-map pullback (source verbatim)
-- statement:
--   Transplanted verbatim from the source: PolyRing n = MvPolynomial (Fin n + Fin n) C; IsAdditivelyFree and IsMultiplicativelyFree (no nontrivial Z-linear / Laurent-monomial relation lies in the prime ideal I); matrixPullback (the ring homomorphism induced by (x,y) -> (Mx, y^M) into the localization at prod y_i); IsRotund (for every 1<=k<=n and rank-k integer matrix M, the image has Krull dimension >= k). These are the genuine algebraic conditions of Zilber's conjecture, tied to I.
-- source:
--   https://github.com/lefttosolve2/open-math-agents/blob/main/statements/wpc-exponential-closedness.lean

import Mathlib

namespace ExpClosedness

/-- Polynomial ring `ℂ[x₁, ..., xₙ, y₁, ..., yₙ]`. -/
abbrev PolyRing (n : ℕ) := MvPolynomial (Fin n ⊕ Fin n) ℂ

/-- A prime ideal `I` in `ℂ[x, y]` is additively free if no nonzero `ℤ`-linear combination
of the `x_i` is constant modulo `I`. -/
def IsAdditivelyFree {n : ℕ} (I : Ideal (PolyRing n)) : Prop :=
  ∀ (m : Fin n → ℤ) (c : ℂ),
    (∑ i : Fin n, MvPolynomial.C (m i : ℂ) * MvPolynomial.X (Sum.inl i)) - MvPolynomial.C c ∈ I →
    m = 0

/-- A prime ideal `I` in `ℂ[x, y]` is multiplicatively free if no nontrivial Laurent
monomial relation `∏_{m_i ≥ 0} y_i^{m_i} = c * ∏_{m_i < 0} y_i^{-m_i}` (`c ≠ 0`) lies in `I`. -/
def IsMultiplicativelyFree {n : ℕ} (I : Ideal (PolyRing n)) : Prop :=
  ∀ (m : Fin n → ℤ) (c : ℂ),
    c ≠ 0 →
    (∏ i : Fin n, MvPolynomial.X (Sum.inr i) ^ (m i).toNat) -
      MvPolynomial.C c * (∏ i : Fin n, MvPolynomial.X (Sum.inr i) ^ (-m i).toNat) ∈ I →
    m = 0

/-- The ring homomorphism `ℂ[u₁, ..., u_k, v₁, ..., v_k] → Localization.Away (∏ y_i)` (modulo `I`)
corresponding to the map `(x, y) ↦ (M x, y^M)`. -/
noncomputable def matrixPullback {n k : ℕ} (I : Ideal (PolyRing n))
    (M : Matrix (Fin k) (Fin n) ℤ) :
    PolyRing k →+* Localization.Away (Ideal.Quotient.mk I (∏ i : Fin n, MvPolynomial.X (Sum.inr i))) :=
  let yProd : PolyRing n ⧸ I := Ideal.Quotient.mk I (∏ i : Fin n, MvPolynomial.X (Sum.inr i))
  let toLoc : PolyRing n →+* Localization.Away yProd :=
    (algebraMap (PolyRing n ⧸ I) (Localization.Away yProd)).comp (Ideal.Quotient.mk I)
  MvPolynomial.eval₂Hom (toLoc.comp MvPolynomial.C) (fun idx =>
    match idx with
    | Sum.inl r =>
        ∑ j : Fin n, toLoc (MvPolynomial.C (M r j : ℂ) * MvPolynomial.X (Sum.inl j))
    | Sum.inr r =>
        (∏ j : Fin n, toLoc (MvPolynomial.X (Sum.inr j)) ^ (M r j).toNat) *
          (IsLocalization.Away.invSelf yProd) ^ (∑ j : Fin n, (-M r j).toNat) *
          (∏ j : Fin n, toLoc (∏ l : Fin n, if l = j then 1 else MvPolynomial.X (Sum.inr l)) ^ (-M r j).toNat))

/-- `I` is rotund if for every `1 ≤ k ≤ n` and every `k × n` integer matrix `M` of rank `k`,
the image of `V(I)` under `(x, y) ↦ (M x, y^M)` has Zariski dimension at least `k`. -/
def IsRotund {n : ℕ} (I : Ideal (PolyRing n)) : Prop :=
  ∀ (k : ℕ) (M : Matrix (Fin k) (Fin n) ℤ),
    1 ≤ k →
    (M.map (Int.castRingHom ℚ)).rank = k →
    (k : WithBot ℕ∞) ≤ ringKrullDim (PolyRing k ⧸ RingHom.ker (matrixPullback I M))


end ExpClosedness


