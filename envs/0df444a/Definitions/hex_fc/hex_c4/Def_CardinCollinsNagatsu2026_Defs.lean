-- Prove2me | Definitions.hex_fc.hex_c4.Def_CardinCollinsNagatsu2026_Defs
-- name    : CardinCollinsNagatsu2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T02:22:46.590217+00:00
-- url     : https://prove2.me/theorems/fcc47e1b-283f-5ee6-b4fc-9de2031920f0
-- title:
--   Centered monomials of random permutation matrices: definitions
-- statement:
--   Expectation over a uniform random permutation of {0,...,N-1} as a finite average; matrix entries s_ij; monomials over a set of positions; centering [Z] = Z - E Z; matchings and p_N(E) = 1/(N)_{|E|}; the block coefficient H_N(b_0; b_1,...,b_s) of (3.1); the singleton coefficient a_k(N); the leading term ã_k(N); alpha_l and beta_l; independent Bernoulli expectation; the moments g_N(E,l) and h_N(E,l); weakly monotone transposition words and the block-crossing words M°(D,g); the shortest-word count L_s of (4.1)-(4.2); the limit profile Phi_k.
-- source:
--   Y. Cardin, B. Collins and M. Nagatsu, Moments of centered monomials in random permutation matrices, arXiv:2612.13224v1 (2026), Sections 2 to 6 (all definitions)

import Mathlib

/-!
# Cardin, Collins and Nagatsu (2026): moments of centered monomials in random permutation matrices

Definitions for Y. Cardin, B. Collins and M. Nagatsu, *Moments of centered monomials in random
permutation matrices*, arXiv:2612.13224v1 (2026).

A uniform random permutation `g` of `Fin N` gives the permutation matrix `S = (s_ij)` with
`s_ij = 1` if `g i = j` and `0` otherwise. Expectations are finite averages over all `N!`
permutations. Matrix positions are pairs `(i, j) : Fin N × Fin N` (the paper's indices start at
1, ours at 0). Centering is `[Z] = Z - E Z`.
-/

namespace CardinCollinsNagatsu2026

open Finset

noncomputable section

/-- Expectation under the uniform distribution on permutations of `Fin N`. -/
def permExp (N : ℕ) (f : Equiv.Perm (Fin N) → ℝ) : ℝ :=
  (∑ g : Equiv.Perm (Fin N), f g) / (N.factorial : ℝ)

/-- The entry `s_e = s_ij` of the permutation matrix of `g`, for the position `e = (i, j)`. -/
def entry {N : ℕ} (e : Fin N × Fin N) (g : Equiv.Perm (Fin N)) : ℝ :=
  if g e.1 = e.2 then 1 else 0

/-- The monomial `Z = ∏_{e ∈ E} s_e` of a set of positions `E`. -/
def monomial {N : ℕ} (E : Finset (Fin N × Fin N)) (g : Equiv.Perm (Fin N)) : ℝ :=
  ∏ e ∈ E, entry e g

/-- The centered random variable `[Z] = Z - E Z`. -/
def centered (N : ℕ) (Z : Equiv.Perm (Fin N) → ℝ) (g : Equiv.Perm (Fin N)) : ℝ :=
  Z g - permExp N Z

/-- A set of positions is a matching: no two distinct positions share a row or a column. -/
def IsMatching {N : ℕ} (E : Finset (Fin N × Fin N)) : Prop :=
  ∀ e ∈ E, ∀ e' ∈ E, (e.1 = e'.1 ∨ e.2 = e'.2) → e = e'

/-- `p_N(E)`: `1 / (N)_{|E|}` if `E` is a matching and `0` otherwise, where
`(N)_q = N (N - 1) ⋯ (N - q + 1)` is `Nat.descFactorial N q`. -/
def matchProb (N : ℕ) (E : Finset (Fin N × Fin N)) : ℝ := by
  classical
  exact if IsMatching E then 1 / (N.descFactorial E.card : ℝ) else 0

/-- The block coefficient `H_N(b_0; b_1, …, b_s)` of equation (3.1) (`eq:H-def`):
`∑_{C ⊆ [s]} (-1)^{s - |C|} / (N)_{b_0 + ∑_{t ∈ C} b_t} · ∏_{t ∉ C} 1 / (N)_{b_t}`. -/
def Hfun (N b0 : ℕ) {s : ℕ} (b : Fin s → ℕ) : ℝ :=
  ∑ C ∈ (univ : Finset (Fin s)).powerset,
    (-1 : ℝ) ^ (s - C.card) * (1 / (N.descFactorial (b0 + ∑ t ∈ C, b t) : ℝ)) *
      ∏ t ∈ univ \ C, (1 / (N.descFactorial (b t) : ℝ))

/-- The singleton coefficient `a_k(N) = E ∏_{i=1}^{k} [s_ii]`: the moment of the first `k`
centered diagonal entries (for `k ≤ N`; for `k > N` all `N` diagonal entries are used). -/
def diagMoment (N k : ℕ) : ℝ :=
  permExp N (fun g => ∏ i ∈ univ.filter (fun i : Fin N => (i : ℕ) < k),
    centered N (entry (i, i)) g)

/-- The leading term `ã_k(N)`: `(2r - 1)!! N^{-3r}` for `k = 2r`, and
`(4r/3) (2r + 1)!! N^{-3r-2}` for `k = 2r + 1`. -/
def aTilde (N k : ℕ) : ℝ :=
  if Even k then ((k - 1).doubleFactorial : ℝ) / (N : ℝ) ^ (3 * (k / 2))
  else (4 * ((k / 2 : ℕ) : ℝ) / 3) * (k.doubleFactorial : ℝ) / (N : ℝ) ^ (3 * (k / 2) + 2)

/-- `α_ℓ = (1 - 1/N)^ℓ - (-1/N)^ℓ`. -/
def alphaCoef (N ℓ : ℕ) : ℝ := (1 - 1 / (N : ℝ)) ^ ℓ - (-1 / (N : ℝ)) ^ ℓ

/-- `β_ℓ = (1/N)(1 - 1/N)^ℓ + (1 - 1/N)(-1/N)^ℓ`. -/
def betaCoef (N ℓ : ℕ) : ℝ :=
  1 / (N : ℝ) * (1 - 1 / (N : ℝ)) ^ ℓ + (1 - 1 / (N : ℝ)) * (-1 / (N : ℝ)) ^ ℓ

/-- Expectation for a family `(X_i)_{i ∈ ι}` of independent Bernoulli variables of mean `p`:
the outcome `x : ι → Bool` has weight `∏_i (p if x i else 1 - p)`. -/
def bernExp {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  ∑ x : ι → Bool, (∏ i, if x i then p else 1 - p) * f x

/-- The permutation moment `g_N(E, ℓ) = E ∏_{e ∈ E} [s_e]^{ℓ_e}`. -/
def gMoment (N : ℕ) (E : Finset (Fin N × Fin N)) (ℓ : Fin N × Fin N → ℕ) : ℝ :=
  permExp N (fun g => ∏ e ∈ E, (centered N (entry e) g) ^ (ℓ e))

/-- The Bernoulli moment `h_N(E, ℓ) = E ∏_{e ∈ E} [X_e]^{ℓ_e}`, where the `X_e` are independent
Bernoulli variables of mean `1/N` and `[X_e] = X_e - 1/N`. -/
def hMoment (N : ℕ) (E : Finset (Fin N × Fin N)) (ℓ : Fin N × Fin N → ℕ) : ℝ :=
  bernExp (ι := E) (1 / (N : ℝ))
    (fun x => ∏ e : E, ((if x e then (1 : ℝ) else 0) - 1 / (N : ℝ)) ^ (ℓ e))

/-- A weakly monotone transposition word of length `g` on the ordered alphabet `Fin Q`:
letters `(u_l, v_l)` with `u_l < v_l` and `v_1 ≤ ⋯ ≤ v_g`. -/
def IsWMWord {Q g : ℕ} (w : Fin g → Fin Q × Fin Q) : Prop :=
  (∀ l, (w l).1 < (w l).2) ∧ Monotone (fun l => (w l).2)

/-- `𝔐°(𝒟, g)`: the weakly monotone words of length `g` on `Fin Q` that cross every centered
block. The ordered set partition `𝒟 = (A_0, B_1, …, B_s)` is encoded by a labelling
`lab : Fin Q → Option (Fin s)` (`none` is the base block `A_0`, `some t` is `B_t`); a letter
crosses `B_t` when exactly one of its endpoints lies in `B_t`. -/
def crossingWords (Q g s : ℕ) (lab : Fin Q → Option (Fin s)) :
    Finset (Fin g → Fin Q × Fin Q) := by
  classical
  exact univ.filter (fun w => IsWMWord w ∧
    ∀ t : Fin s, ∃ l, (lab (w l).1 = some t) ≠ (lab (w l).2 = some t))

/-- The shortest-word count `L_s(b_0; b_1, …, b_s)` of equations (4.1) and (4.2):
`L_0 = 1`, `L_1 = b_0 b_1`, `L_{2r} = (2r-1)!! ∏ b_t`, and
`L_{2r+1} = (∏ b_t) [(2r+1)!! b_0 + (2r-3)!! ∑_{|I| = 3} (1 + ∑_{i ∈ I} b_i)]` with
`(-1)!! = 1` (here `(s - 4)‼` with truncated subtraction gives `0‼ = 1` at `s = 3`). -/
def Lcount (b0 : ℕ) {s : ℕ} (b : Fin s → ℕ) : ℕ :=
  if s = 0 then 1
  else if s = 1 then b0 * ∏ t, b t
  else if s % 2 = 0 then (s - 1).doubleFactorial * ∏ t, b t
  else (∏ t, b t) * (s.doubleFactorial * b0 +
    (s - 4).doubleFactorial * ∑ I ∈ (univ : Finset (Fin s)).powersetCard 3, (1 + ∑ i ∈ I, b i))

/-- The limit profile `Φ_k(u)`: `cosh x` for even `k` and `sinh x / x` for odd `k`, where
`x = (2/3) √u`, with value one at `u = 0`. -/
def Phi (k : ℕ) (u : ℝ) : ℝ :=
  if Even k then Real.cosh (2 / 3 * Real.sqrt u)
  else if u = 0 then 1 else Real.sinh (2 / 3 * Real.sqrt u) / (2 / 3 * Real.sqrt u)

end

end CardinCollinsNagatsu2026


