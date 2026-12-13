-- Prove2me | Definitions.hex_36.hex_69.Def_Xiang2026Coherence_Defs
-- name    : Xiang2026Coherence_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T16:15:49.586377+00:00
-- url     : https://prove2.me/theorems/3669af5a-379d-5897-8db9-eda89e547f29
-- title:
--   Outcomes, Hamming weight, the witness C_n, product and mixture distributions, g, the quantum distribution, CHSH, Svetlichny operator and coefficients
-- statement:
--   Outcome n is Fin n → Bool (true = output 1) and weight a counts the ones. C n p = (1/2)|E - O| where E sums p(A)p(A') over ordered pairs of distinct even-weight outcomes and O the same over odd-weight outcomes (eq. 2). prodDist x is the product distribution with x i = p_i(0); twoBranch γ x y = γ prodDist x + (1-γ) prodDist y (model 1); mixDist γ x = Σ_j γ_j prodDist (x j). gfun r s = ∏ r_i + ∏ s_i - 2 ∏ (r_i + s_i)/2 (eq. 12). quantumDist n is 2^{-(n-1)} on even-weight outcomes and 0 elsewhere. Pbr r j = ∏_i r_{j,i}, Mbr r j k = ∏_i (r_{j,i} + r_{k,i})/2. IsMultiaffine h: h is affine in each coordinate. chsh a0 a1 b0 b1 = a0b0 + a0b1 + a1b0 - a1b1. eps x = (-1)^{k(k-1)/2}, k = |x|; svetlichny A = Σ_x eps x ∏_i A_i(x_i); IsDeterministic A: all responses are ±1; hhat N Y = Σ_x eps x (-1)^{|Y ∩ x|} (A10).
-- source:
--   Y. Xiang, The single-particle coherence witness in networks: exact classical bound and product-branch hierarchy, arXiv:2612.15921 (2026), Sections 2 to 6 and Appendix A

import Mathlib

/-!
# Definitions for Xiang (2026), the single-particle coherence witness in networks

Source: Y. Xiang, "The single-particle coherence witness in networks: exact classical bound
and product-branch hierarchy", arXiv:2612.15921 (2026). The witness `C_n` was introduced by
Bibak, Del Santo and Dakić, Phys. Rev. Lett. 133, 230201 (2024).

Conventions. An outcome of `n` parties is `a : Fin n → Bool`, with `a i = true` meaning that
party `i` outputs `1`. A local distribution of party `i` is recorded by the number
`x i = p_i(0)`, the probability of output `0`; the probability of output `1` is `1 - x i`.
-/

namespace Xiang2026Coherence

open Finset

/-- Outcomes of `n` parties: `a i = true` means party `i` outputs `1`. -/
abbrev Outcome (n : ℕ) := Fin n → Bool

/-- The Hamming weight `|a|`: the number of parties that output `1`. -/
def weight {n : ℕ} (a : Outcome n) : ℕ := (univ.filter fun i => a i = true).card

/-- The witness (2): one half of the absolute difference between the sum of `p(A) p(A')`
over ordered pairs of distinct even-weight outcomes and the same sum over odd-weight
outcomes. -/
noncomputable def C (n : ℕ) (p : Outcome n → ℝ) : ℝ :=
  (1 / 2) * |(∑ A : Outcome n, ∑ A' : Outcome n,
      if Even (weight A) ∧ Even (weight A') ∧ A' ≠ A then p A * p A' else 0) -
    (∑ B : Outcome n, ∑ B' : Outcome n,
      if ¬ Even (weight B) ∧ ¬ Even (weight B') ∧ B' ≠ B then p B * p B' else 0)|

/-- The product distribution `∏ pᵢ(aᵢ)`, where `x i = pᵢ(0)` and `1 - x i = pᵢ(1)`. -/
def prodDist {n : ℕ} (x : Fin n → ℝ) (a : Outcome n) : ℝ :=
  ∏ i, if a i then 1 - x i else x i

/-- The two-branch classical model (1): `γ ∏ pᵢ(aᵢ) + (1 - γ) ∏ qᵢ(aᵢ)`. -/
def twoBranch {n : ℕ} (γ : ℝ) (x y : Fin n → ℝ) (a : Outcome n) : ℝ :=
  γ * prodDist x a + (1 - γ) * prodDist y a

/-- The `m`-branch classical model (22): `∑ⱼ γⱼ ∏ᵢ pᵢ⁽ʲ⁾(aᵢ)`. -/
def mixDist {n m : ℕ} (γ : Fin m → ℝ) (x : Fin m → Fin n → ℝ) (a : Outcome n) : ℝ :=
  ∑ j, γ j * prodDist (x j) a

/-- The function (12): `g(r, s) = ∏ rᵢ + ∏ sᵢ - 2 ∏ (rᵢ + sᵢ)/2`. -/
noncomputable def gfun {n : ℕ} (r s : Fin n → ℝ) : ℝ :=
  ∏ i, r i + ∏ i, s i - 2 * ∏ i, (r i + s i) / 2

/-- The postselected quantum distribution: uniform, `2^{-(n-1)}`, on the even-weight
outcomes, and `0` on the odd-weight outcomes. -/
noncomputable def quantumDist (n : ℕ) (a : Outcome n) : ℝ :=
  if Even (weight a) then (1 / 2 : ℝ) ^ (n - 1) else 0

/-- `Pⱼ = ∏ᵢ rᵢ⁽ʲ⁾` in (23). -/
def Pbr {n m : ℕ} (r : Fin m → Fin n → ℝ) (j : Fin m) : ℝ := ∏ i, r j i

/-- `Mⱼₖ = ∏ᵢ (rᵢ⁽ʲ⁾ + rᵢ⁽ᵏ⁾)/2` in (23). -/
noncomputable def Mbr {n m : ℕ} (r : Fin m → Fin n → ℝ) (j k : Fin m) : ℝ := ∏ i, (r j i + r k i) / 2

/-- A real function on `ι → ℝ` is multilinear in the sense of Lemma 1: affine in each
variable separately. -/
def IsMultiaffine {ι : Type*} [DecidableEq ι] (h : (ι → ℝ) → ℝ) : Prop :=
  ∀ (x : ι → ℝ) (i : ι), ∃ c d : ℝ, ∀ t : ℝ, h (Function.update x i t) = c + d * t

/-- The CHSH expression (34). -/
def chsh (a0 a1 b0 b1 : ℤ) : ℤ := a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1

/-- The Svetlichny sign `ε_x = (-1)^{k(k-1)/2}`, `k = |x|`. -/
def eps {N : ℕ} (x : Fin N → Bool) : ℤ := (-1) ^ (weight x * (weight x - 1) / 2)

/-- The Svetlichny operator (35) evaluated on responses `A i b = A_i^{(b)}`. -/
def svetlichny {N : ℕ} (A : Fin N → Bool → ℤ) : ℤ :=
  ∑ x : Fin N → Bool, eps x * ∏ i, A i (x i)

/-- A deterministic local-hidden-variable strategy: every response is `+1` or `-1`. -/
def IsDeterministic {N : ℕ} (A : Fin N → Bool → ℤ) : Prop := ∀ i b, A i b = 1 ∨ A i b = -1

/-- The coefficient (A10): `ĥ(Y) = ∑ₓ ε_x (-1)^{∑_{i ∈ Y} xᵢ}`. -/
def hhat (N : ℕ) (Y : Finset (Fin N)) : ℤ :=
  ∑ x : Fin N → Bool, eps x * (-1) ^ (Y.filter fun i => x i = true).card

end Xiang2026Coherence


