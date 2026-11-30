-- Prove2me | Definitions.hex_3e.hex_d2.Def_NetworkEquilibriumCLS_LinearNash_BilinearPotential
-- name    : NetworkEquilibriumCLS_LinearNash_BilinearPotential
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T23:01:10.462065+00:00
-- url     : https://prove2.me/theorems/3ed2bb3c-8f8e-4a44-8634-4162468e66f2
-- title:
--   The bilinear potential $\Phi$ of Section 4 as an explicit rational quadratic, and its two-way decoder
-- statement:
--   Let $p(z)=\tfrac12 z^\top Qz+c^\top z$ be a rational quadratic on $[0,1]^m$ and $h(b)=\sum_q\beta_q b_q+\sum_{q<r}w_{qr}b_qb_r$ an integer bilinear polynomial on $n$ bits. This file makes the construction of Section 4.1 explicit over $\mathbb Q$.
--
--   1. **Normalization.** $\lambda=\max(1,\max_i|Q_{ii}|)$ and $p'=p/\lambda$ (`normalizeQ`), so $|Q'_{ii}|\le1$ and $p'$ has the same KKT points as $p$.
--   2. **Coordinates.** The $n(2m+2)$ variables $x_q,y_q\in[0,1]^m$, $s_q,s'_q$ are laid out block by block: block $q$ occupies indices $q(2m+2),\dots,q(2m+2)+2m+1$ in the order $x_{q,1..m},y_{q,1..m},s_q,s'_q$ (`coordIndex`, inverse `coordOf`).
--   3. **The quadratic $\Phi$.** With $\tau=1/(4mW)$, $W=1+\max_q\sum_{r}|w_{qr}|$ (`tauQ`), `phiQuadratic p h` is the rational quadratic on $\mathbb Q^{n(2m+2)}$ with zero diagonal whose off-diagonal entry $Q_{kl}$ is the coefficient of the monomial $v_kv_l$ and whose linear coefficient $c_k$ is the coefficient of $v_k$ in
--   $$\Phi=h(\tilde b)+\sum_{q}\Big(\tfrac{\tau^2}{4}\hat P(x_q,y_q)+\tfrac{\tau}{4}\bar s_q\sum_j d_{q,j}-\tfrac18 s_qs'_q\Big),\qquad \tilde b_q=\bar s_q-\tau\sum_j d_{q,j},$$
--   built from $p'$ (Eq. (6)). Explicitly, across blocks the coefficient is $w_{qr}\ell(a)\ell(b)$ with $\ell=\tfrac12$ on controls, $-\tau$ on $x$, $+\tau$ on $y$; within a block: $x_iy_i:\tfrac{\tau^2}4Q'_{ii}$, $x_iy_j:\tfrac{\tau^2}4(\tfrac{Q'_{ij}}2+1)$, $x_ix_j,y_iy_j:\tfrac{\tau^2}4(\tfrac{Q'_{ij}}2-1)$, $s x_j, s'x_j:\tfrac\tau8$, $sy_j,s'y_j:-\tfrac\tau8$, $ss':-\tfrac18$; linear: $x_i:\tfrac{\tau^2}4c'_i-\tau\beta_q$, $y_i:\tfrac{\tau^2}4c'_i+\tau\beta_q$, $s,s':\tfrac{\beta_q}2$.
--   4. **Two-way decoder.** For the flat list $z$ of a candidate point, `bilinearDecode m z` computes the control averages $\bar s_q=(s_q+s'_q)/2$; if some block has $0<\bar s_q<1$, it returns the averaged copy $((x_{q,i}+y_{q,i})/2)_i$ of the first such block, and otherwise the bit vector $(\bar s_q=1)_q$.
--
--   These objects realize the instance map and decoder of Theorem 4.5 (Quadratic-KKT $\le_p$ Bilinear-KKT) on exact rational data.
-- source:
--   Anagnostides, Panageas and Yan, The Complexity of Nash Equilibrium in Network Congestion and Coordination Games, STOC 2027 submission #653 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/653.pdf), Section 4.1 (pp.10-11), Eqs. (4)-(6), and Theorem 4.5 (p.14)

import Mathlib
import Definitions.hex_56.hex_ef.Def_NetworkEquilibriumCLS_LinearNash_Potential

open Finset

namespace NetworkEquilibriumCLS.LinearNash

/-- Normalization scale `max(1, max_i |Q_ii|)` (Section 2.1: positive rescaling preserves KKT points). -/
def diagScale {m : ℕ} (p : Quadratic m) : ℚ :=
  (List.ofFn fun i => |p.Q i i|).foldr max 1

theorem one_le_diagScale {m : ℕ} (p : Quadratic m) : 1 ≤ diagScale p := by
  unfold diagScale
  induction (List.ofFn fun i => |p.Q i i|) with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; exact le_max_of_le_right ih

/-- The quadratic divided by `diagScale p`, so that every `|Q_ii| ≤ 1`. -/
def normalizeQ {m : ℕ} (p : Quadratic m) : Quadratic m where
  Q i j := p.Q i j / diagScale p
  c i := p.c i / diagScale p
  symmetric i j := by rw [p.symmetric]

/-- Rational value of `τ = 1/(4 m W)`. -/
def tauQ {n : ℕ} (m : ℕ) (h : BooleanPolynomial n) : ℚ := 1 / (4 * (m : ℚ) * (rowBound h : ℚ))

/-- Offset of a coordinate inside its block of length `2m+2`: `x_i ↦ i`, `y_i ↦ m+i`,
`s ↦ 2m`, `s' ↦ 2m+1`. -/
def blockOffset {m : ℕ} : ((Bool × Fin m) ⊕ Bool) → ℕ
  | .inl (false, i) => i.val
  | .inl (true, i) => m + i.val
  | .inr false => 2 * m
  | .inr true => 2 * m + 1

theorem blockOffset_lt {m : ℕ} (k : (Bool × Fin m) ⊕ Bool) : blockOffset k < 2 * m + 2 := by
  rcases k with ⟨b, i⟩ | b <;> [cases b; cases b] <;> simp [blockOffset] <;> omega

/-- Flat index of a coordinate of `Coordinate m n` in `Fin (n * (2m+2))`. -/
def coordIndex {m n : ℕ} (c : Coordinate m n) : Fin (n * (2 * m + 2)) :=
  ⟨c.1.val * (2 * m + 2) + blockOffset c.2, by
    have h1 := blockOffset_lt c.2
    have h2 : c.1.val + 1 ≤ n := c.1.isLt
    calc c.1.val * (2 * m + 2) + blockOffset c.2 < (c.1.val + 1) * (2 * m + 2) := by
          rw [add_mul, one_mul]; omega
      _ ≤ n * (2 * m + 2) := Nat.mul_le_mul_right _ h2⟩

/-- Coordinate kind of an offset `o < 2m+2` (offsets `≥ 2m+1` map to `s'`). -/
def kindOf (m o : ℕ) : (Bool × Fin m) ⊕ Bool :=
  if h1 : o < m then .inl (false, ⟨o, h1⟩)
  else if h2 : o < 2 * m then .inl (true, ⟨o - m, by omega⟩)
  else if o = 2 * m then .inr false else .inr true

/-- Inverse of `coordIndex`. -/
def coordOf {m n : ℕ} (k : Fin (n * (2 * m + 2))) : Coordinate m n :=
  (⟨k.val / (2 * m + 2), by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; exact k.isLt⟩,
    kindOf m (k.val % (2 * m + 2)))

/-- Coefficient of `v_a` in the shifted Boolean argument `b̃` of its block:
`1/2` for the controls, `-τ` for `x`, `+τ` for `y` (Section 4.1). -/
def shiftCoeff {n : ℕ} (m : ℕ) (h : BooleanPolynomial n) : ((Bool × Fin m) ⊕ Bool) → ℚ
  | .inl (false, _) => -tauQ m h
  | .inl (true, _) => tauQ m h
  | .inr _ => 1 / 2

/-- Coefficient of the monomial `v_a v_b` (`a ≠ b`) in the potential (6) built from the
normalized quadratic `p' = normalizeQ p`. -/
def pairCoeff {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n)
    (a b : Coordinate m n) : ℚ :=
  if a.1 ≠ b.1 then (symmetricWeight h a.1 b.1 : ℚ) * shiftCoeff m h a.2 * shiftCoeff m h b.2
  else
    let τ := tauQ m h
    let Q := (normalizeQ p).Q
    match a.2, b.2 with
    | .inl (false, i), .inl (true, j) =>
        if i = j then τ ^ 2 / 4 * Q i i else τ ^ 2 / 4 * (Q i j / 2 + 1)
    | .inl (true, i), .inl (false, j) =>
        if i = j then τ ^ 2 / 4 * Q i i else τ ^ 2 / 4 * (Q i j / 2 + 1)
    | .inl (false, i), .inl (false, j) => if i = j then 0 else τ ^ 2 / 4 * (Q i j / 2 - 1)
    | .inl (true, i), .inl (true, j) => if i = j then 0 else τ ^ 2 / 4 * (Q i j / 2 - 1)
    | .inr false, .inr true => -1 / 8
    | .inr true, .inr false => -1 / 8
    | .inr _, .inl (false, _) => τ / 8
    | .inl (false, _), .inr _ => τ / 8
    | .inr _, .inl (true, _) => -τ / 8
    | .inl (true, _), .inr _ => -τ / 8
    | .inr _, .inr _ => 0

/-- Coefficient of the linear monomial `v_a` in the potential (6). -/
def linCoeff {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n) (a : Coordinate m n) : ℚ :=
  let τ := tauQ m h
  match a.2 with
  | .inl (false, i) => τ ^ 2 / 4 * (normalizeQ p).c i - τ * h.beta a.1
  | .inl (true, i) => τ ^ 2 / 4 * (normalizeQ p).c i + τ * h.beta a.1
  | .inr _ => (h.beta a.1 : ℚ) / 2

/-- The bilinear quadratic of Section 4.1 in the flat coordinates `Fin (n(2m+2))`:
`quadraticValue (phiQuadratic p h) z = Φ(z ∘ coordIndex)` where `Φ = potential (normalizeQ p) h`.
Off-diagonal entries are symmetrized monomial coefficients, the diagonal is zero. -/
def phiQuadratic {m n : ℕ} (p : Quadratic m) (h : BooleanPolynomial n) :
    Quadratic (n * (2 * m + 2)) where
  Q k l := if k = l then 0 else (pairCoeff p h (coordOf k) (coordOf l) + pairCoeff p h (coordOf l) (coordOf k)) / 2
  c k := linCoeff p h (coordOf k)
  symmetric k l := by
    by_cases hkl : k = l
    · subst hkl; rfl
    · rw [if_neg hkl, if_neg (Ne.symm hkl), add_comm]

/-- Control average of block `q` read from the flat list of a candidate KKT point. -/
def flatControl (m : ℕ) (zs : List ℚ) (q : ℕ) : ℚ :=
  (zs.getD (q * (2 * m + 2) + 2 * m) 0 + zs.getD (q * (2 * m + 2) + 2 * m + 1) 0) / 2

/-- Two-way decoder of Theorem 4.5 on the flat list `zs` of a KKT point of `phiQuadratic`:
if some block has a fractional control average, return the averaged copy `z_q` of the first
such block (`inl`); otherwise return the Boolean vector of control averages (`inr`). -/
def bilinearDecode (m : ℕ) (zs : List ℚ) : List ℚ ⊕ List Bool :=
  let n := zs.length / (2 * m + 2)
  match (List.range n).find? (fun q => decide (0 < flatControl m zs q ∧ flatControl m zs q < 1)) with
  | some q => .inl ((List.range m).map fun i =>
      (zs.getD (q * (2 * m + 2) + i) 0 + zs.getD (q * (2 * m + 2) + m + i) 0) / 2)
  | none => .inr ((List.range n).map fun q => decide (flatControl m zs q = 1))

end NetworkEquilibriumCLS.LinearNash


