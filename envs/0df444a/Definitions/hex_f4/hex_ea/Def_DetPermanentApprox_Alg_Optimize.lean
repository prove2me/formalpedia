-- Prove2me | Definitions.hex_f4.hex_ea.Def_DetPermanentApprox_Alg_Optimize
-- name    : DetPermanentApprox_Alg_Optimize
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T18:09:55.015415+00:00
-- url     : https://prove2.me/theorems/f4ea4c13-b8c9-45d4-96ba-676c96fdbbc0
-- title:
--   Phase B: projected subgradient minimization of the convex surrogate
-- statement:
--   Phase B of the permanent approximation algorithm: a projected subgradient method for the convex surrogate dual objective of Theorem 3.1, run in multiplicative coordinates $x_v=e^{\theta_v}$.
--
--   Let $C$ be an $n\times n$ rational matrix with support graph $G_C$ (rows and columns are the vertices $v$), let $s\ge 2$ be the accuracy parameter, $K=K(s)$ the degree cutoff, $t=1-\delta(s)$ the target marginal and $U=U_{C,s}$ the surrogate polynomial (`matrixSurrogate`). For a positive vector $x$ the edge weights are $w_{ij}(x)=C_{ij}\,x_{\mathrm{row}\,i}\,x_{\mathrm{col}\,j}$ and the weighted degree of $v$ is $d_v(x)=\sum_{e\ni v} w_e(x)$.
--
--   One round, from the current $x$:
--
--   1. If some vertex has $d_v(x)>3K/8$ (the first such $v$ in a fixed order), the gradient is that of $\log d_v$: $g_v=1$ and $g_z=w_{vz}/d_v$ for $z\neq v$.
--   2. Otherwise $g_z=(D_zU)(w(x))-t$, where $D_z=\sum_{e\ni z}X_e\,\partial/\partial X_e$ is the vertex Euler derivative, and the value
--   $$V=\frac{\operatorname{expUpper}\big(U(w(x))\big)}{\prod_v x_v}$$
--   is recorded; $\operatorname{expUpper}(u)$ is a Taylor upper estimate of $e^u$.
--
--   The gradient is rounded down to precision $2^{-P}$, and the update is $x_v\leftarrow \operatorname{clip}\big(x_v(1-h\,\tilde g_v)\big)$ with step $h=2^{-\mathrm{stepExp}}$ and clipping to $[2^{-2R},2^{2R}]$, $R=\lceil R_0\rceil$ with $R_0=2n^2(n+p)/\delta$ the box radius of Lemma 4.2. After the prescribed number of rounds from $x=\mathbf 1$, the output `optValue` is the least recorded value.
--
--   This is a variant of Algorithm 2 (Appendix A) in which the surrogate is evaluated exactly on rational weights rather than through monomial-wise exponential approximations.
-- source:
--   Dong–Jain, A deterministic (1+ε)^n approximation for the permanent of a nonnegative matrix (STOC 2027 #704), Appendix A, Algorithm 2 and Lemma 4.3 (variant with exact rational evaluation of the surrogate of Theorem 3.1)

import Mathlib
import Definitions.hex_d5.hex_ac.Def_DetPermanentApprox_Main_Numerical

/-!
Phase B of the algorithm used for the main theorem (a variant of Algorithm 2, Appendix A of
Dong–Jain, STOC 2027 #704): projected subgradient method in multiplicative coordinates
`x_v = e^{θ_v}`, with exact rational edge weights `C_e x_u x_v`, exact rational evaluation of
the surrogate polynomial and its vertex derivatives, dyadic rounding of the gradient, and
recorded values `expUpper (U(w)) / ∏ x` (upper estimates of `exp(U(w(θ)) - Σ θ)`).
-/

namespace DetPermanentApprox.Alg

open DetPermanentApprox.Main
open scoped BigOperators

/-- Rational evaluation of a rational polynomial. -/
noncomputable def evalQ {E : Type} (P : Main.Poly E) (w : E → ℚ) : ℚ := MvPolynomial.eval w P

open Classical in
/-- Vertex Euler derivative `D_v P = Σ_{e ∋ v} X_e ∂P/∂X_e`; for `w = fieldWeights θ`,
`∂/∂θ_v P(w) = (D_v P)(w)`. -/
noncomputable def vertexDerivative {V E : Type} [Fintype E] [DecidableEq E]
    (G : Main.Graph V E) (v : V) (P : Main.Poly E) : Main.Poly E :=
  ∑ e, if Incident G v e then MvPolynomial.X e * MvPolynomial.pderiv e P else 0

variable {n : ℕ}

/-- Edge weights `C_ij x_i x_j` on the support graph of `C`. -/
def fieldWeightsQ (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) :
    Support (realMatrix C) → ℚ :=
  fun e => C e.val.1 e.val.2 * x (Sum.inl e.val.1) * x (Sum.inr e.val.2)

/-- Weighted degree of a vertex. -/
def degreeQ (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) : Vertex n → ℚ
  | .inl i => ∑ j, C i j * x (Sum.inl i) * x (Sum.inr j)
  | .inr j => ∑ i, C i j * x (Sum.inl i) * x (Sum.inr j)

/-- Fixed vertex order: rows then columns. -/
def vertexList (n : ℕ) : List (Vertex n) :=
  List.ofFn (fun i : Fin n => (Sum.inl i : Vertex n)) ++ List.ofFn (fun j : Fin n => (Sum.inr j : Vertex n))

/-- First vertex whose degree exceeds `3K/8` (the correction branch), if any. -/
def correction (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ) : Option (Vertex n) :=
  (vertexList n).find? (fun v => decide (3 * degreeCutoff s / 8 < degreeQ C x v))

/-- Weight of the edge between two vertices of opposite sides (zero otherwise). -/
def pairWeight (C : Matrix (Fin n) (Fin n) ℚ) (x : Vertex n → ℚ) : Vertex n → Vertex n → ℚ
  | .inl i, .inr j => C i j * x (Sum.inl i) * x (Sum.inr j)
  | .inr j, .inl i => C i j * x (Sum.inl i) * x (Sum.inr j)
  | _, _ => 0

/-- Exact gradient: of `log d_v` in the correction branch, of the surrogate objective
`U(w(θ)) - t Σ θ` otherwise. -/
noncomputable def gradientQ (C : Matrix (Fin n) (Fin n) ℚ) (s : ℕ) (x : Vertex n → ℚ) :
    Vertex n → ℚ :=
  match correction C s x with
  | some v => fun (z : Vertex n) => if z = v then 1 else pairWeight C x v z / degreeQ C x v
  | none => fun z =>
      evalQ (vertexDerivative (supportGraph (realMatrix C)) z (matrixSurrogate C s))
        (fieldWeightsQ C x) - targetMarginal s

/-- Integer box half-width (in units of `log 2` per two): `x_v ∈ [2^{-2R1}, 2^{2R1}]`. -/
noncomputable def boxInt (n p s : ℕ) : ℕ := ⌈boxRadius n p s⌉₊

/-- Gradient rounding precision. -/
noncomputable def gradPrec (n p s : ℕ) : ℕ := Nat.clog 2 (768 * 2 ^ s * n * boxInt n p s)

/-- Step size exponent: step `h = 2^{-stepExp}`. -/
noncomputable def stepExp (n p s : ℕ) : ℕ :=
  Nat.clog 2 (64 * 2 ^ s * (108 * n * boxInt n p s + 32 * n))

/-- Number of rounds. -/
noncomputable def rounds (n p s : ℕ) : ℕ :=
  ⌈4 * (n : ℚ) * boxRadius n p s ^ 2 * 2 ^ stepExp n p s * (16 * 2 ^ s)⌉₊ + 1

/-- Downward dyadic rounding. -/
noncomputable def roundDown (q : ℚ) (P : ℕ) : ℚ := (⌊q * 2 ^ P⌋ : ℚ) / 2 ^ P

/-- Clipping of a multiplicative coordinate to `[2^{-2R1}, 2^{2R1}]`. -/
def clipX (R : ℕ) (q : ℚ) : ℚ := min ((2 : ℚ) ^ (2 * R)) (max (1 / (2 : ℚ) ^ (2 * R)) q)

/-- Exponential: Taylor degree and slack exponent. -/
noncomputable def expDegree (n s : ℕ) : ℕ := 6 * (n * (⌈degreeCutoff s⌉₊ + 1)) + (s + 5)

/-- Upper approximation of `exp u` for `0 ≤ u ≤ n (K+1)`. -/
noncomputable def expUpper (n s : ℕ) (u : ℚ) : ℚ :=
  (∑ j ∈ Finset.range (expDegree n s + 1), u ^ j / (j.factorial : ℚ)) * (1 + 2 / 2 ^ (s + 5))

/-- State of the iteration: multiplicative coordinates and best recorded value. -/
structure OptState (n : ℕ) where
  x : Vertex n → ℚ
  best : Option ℚ

/-- One round. -/
noncomputable def optStep (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) (st : OptState n) :
    OptState n :=
  let g := fun z => roundDown (gradientQ C s st.x z) (gradPrec n p s)
  let h : ℚ := 1 / 2 ^ stepExp n p s
  let x' := fun z => clipX (boxInt n p s) (st.x z * (1 - h * g z))
  match correction C s st.x with
  | some _ => ⟨x', st.best⟩
  | none =>
      let V := expUpper n s (evalQ (matrixSurrogate C s) (fieldWeightsQ C st.x)) / ∏ z, st.x z
      ⟨x', some (match st.best with | none => V | some b => min b V)⟩

/-- Run all rounds from `x = 1`. -/
noncomputable def optimize (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) : OptState n :=
  (optStep C p s)^[rounds n p s] ⟨fun _ => 1, none⟩

/-- Output of phase B: the least recorded value (0 if nothing was recorded). -/
noncomputable def optValue (C : Matrix (Fin n) (Fin n) ℚ) (p s : ℕ) : ℚ :=
  (optimize C p s).best.getD 0

end DetPermanentApprox.Alg


