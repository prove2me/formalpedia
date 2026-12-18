-- Prove2me | Definitions.hex_49.hex_30.Def_ProperEqExtensive_Mass
-- name    : ProperEqExtensive_Mass
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:01:55.252497+00:00
-- url     : https://prove2.me/theorems/49302d71-3d98-59e7-985f-54bbae51c7a8
-- title:
--   The Section 4 construction: behavioral distribution, constrained maximizers, B_s, λ̄, S* and the adjusted distribution λ*
-- statement:
--   $N=|S|$, $\hat\varepsilon=\varepsilon^{N+1}/(8N^2d)$. For a fully mixed $x$, equation (5): $\lambda(s)=\prod_{ja:s[ja]=1}x[ja]/x[p_j]$. The local context of the proof of Theorem 4.2: $\varepsilon>0$; $x^*$ an $\hat\varepsilon$-sequentially proper best response; $s^\sigma\in S_\sigma$ the strict $\lambda$-maximizer over $S_\sigma$ ("assume there are no ties"). $B_s=\{s^\sigma:\sigma\in\mathrm{supp}\,s\}$; $\bar\lambda(s)=\min_{b\in B_s}\lambda(b)/(2Nd)$; $S^*=\{s\in S:\lambda(s)>\bar\lambda(s)\}$; $\lambda^*=\lambda+\sum_{s\in S\setminus S^*}\alpha(s)\big(\mathbb 1(s)-\sum_{b\in B_s}c(s,b)\mathbb 1(b)\big)$; and $c(s,\cdot)$ is an affine representation of $s$ over $B_s$ with $|c|\le d$ (Lemma 4.4's conclusion).
--
--   **Formalization Note** $\bar\lambda$ is written with `sInf` of the finite set $\lambda(B_s)$, which is nonempty for every pure $s$ ($s[\varnothing]=1$), so it is the printed minimum.
-- source:
--   Zhang, Anagnostides, Fragkia, Balcan and Sandholm, The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games, arXiv:2602.10096v1, Proof of Theorem 4.2, pp. 11-12 (PDF 13-14)

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

noncomputable section

namespace ProperEqExtensive

open Classical

namespace TFDP

variable (T : TFDP)

/-- `N = |S|`, the number of pure sequence-form strategies. -/
def nPure : ℕ := T.pure.card

/-- Theorem 4.2's scale `ε̂ = ε^{N+1} / (8 N² d)` with `N = |S|`, `d = |Σ|`. -/
def epsHat (ε : ℝ) : ℝ := ε ^ (T.nPure + 1) / (8 * (T.nPure : ℝ) ^ 2 * T.m)

/-- Equation (5), p. 11 (PDF 13): the behavioral form of a fully mixed `x`,
`λ(s) = ∏_{ja : s[ja] = 1} β_x(a|j)` with `β_x(a|j) = x[ja] / x[p_j]`. -/
def behav (x : Fin T.m → ℝ) (s : Fin T.m → ℝ) : ℝ :=
  ∏ σ ∈ Finset.univ.filter (fun σ => σ ≠ T.root ∧ s σ = 1), x σ / x (T.pseq σ)

/-- The local context of the proof of Theorem 4.2 (pp. 11-13, PDF 13-15): `ε > 0`, `x*` is an
`ε̂`-sequentially proper best response to `u`, `λ` is its behavioral distribution (5), and for each
sequence `σ`, `s^σ = sel σ` is the pure strategy of maximum `λ`-probability among those playing to
`σ`, with no ties (the source's "assume there are no ties"). -/
def IsSec4Ctx (u : Fin T.m → ℝ) (ε : ℝ) (xs : Fin T.m → ℝ) (sel : Fin T.m → (Fin T.m → ℝ)) :
    Prop :=
  0 < ε ∧ T.IsSeqProperBR u (T.epsHat ε) xs ∧
    ∀ σ, sel σ ∈ T.pureThrough σ ∧
      ∀ s ∈ T.pureThrough σ, s ≠ sel σ → T.behav xs s < T.behav xs (sel σ)

/-- `supp s`, the sequences played by `s`. -/
def suppSeq (s : Fin T.m → ℝ) : Finset (Fin T.m) := Finset.univ.filter (fun σ => s σ ≠ 0)

/-- Lemma 4.4: `B_s = {s^σ : σ ∈ supp s}`. -/
def basisB (sel : Fin T.m → (Fin T.m → ℝ)) (s : Fin T.m → ℝ) : Finset (Fin T.m → ℝ) :=
  (T.suppSeq s).image sel

/-- Lemma 4.5: `λ̄(s) = min_{s^σ ∈ B_s} λ(s^σ) / (2 N d)` (the minimum of a finite set, nonempty
for pure `s` since `s[∅] = 1`). -/
def lamBar (xs : Fin T.m → ℝ) (sel : Fin T.m → (Fin T.m → ℝ)) (s : Fin T.m → ℝ) : ℝ :=
  sInf (T.behav xs '' (T.basisB sel s : Set (Fin T.m → ℝ))) / (2 * T.nPure * T.m)

/-- `S* = {s ∈ S : λ(s) > λ̄(s)}`. -/
def sStar (xs : Fin T.m → ℝ) (sel : Fin T.m → (Fin T.m → ℝ)) : Finset (Fin T.m → ℝ) :=
  T.pure.filter (fun s => T.lamBar xs sel s < T.behav xs s)

/-- p. 12 (PDF 14): the adjusted distribution
`λ* = λ + ∑_{s ∉ S*} α(s) (1(s) − ∑_{s^σ ∈ B_s} c(s,σ) 1(s^σ))`, with affine coefficients
`c s b` (for `b ∈ B_s`) and free masses `α`. -/
def lamStar (xs : Fin T.m → ℝ) (sel : Fin T.m → (Fin T.m → ℝ))
    (c : (Fin T.m → ℝ) → (Fin T.m → ℝ) → ℝ) (α : (Fin T.m → ℝ) → ℝ) (s0 : Fin T.m → ℝ) : ℝ :=
  T.behav xs s0 + ∑ s ∈ T.pure \ T.sStar xs sel,
    α s * ((if s0 = s then 1 else 0) - ∑ b ∈ T.basisB sel s, c s b * (if s0 = b then 1 else 0))

/-- The conclusions of Lemma 4.4 for the coefficients `c s · ` of `s`: `s = ∑_{b ∈ B_s} c(s,b) b`,
`∑_{b ∈ B_s} c(s,b) = 1`, `|c(s,b)| ≤ d`. -/
def IsAffineRep (sel : Fin T.m → (Fin T.m → ℝ)) (s : Fin T.m → ℝ) (c : (Fin T.m → ℝ) → ℝ) :
    Prop :=
  ∑ b ∈ T.basisB sel s, c b • b = s ∧ ∑ b ∈ T.basisB sel s, c b = 1 ∧
    ∀ b ∈ T.basisB sel s, |c b| ≤ T.m

end TFDP

end ProperEqExtensive


