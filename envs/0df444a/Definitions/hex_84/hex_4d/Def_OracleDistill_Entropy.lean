-- Prove2me | Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy
-- name    : OracleDistill_Entropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:28:41.118504+00:00
-- url     : https://prove2.me/theorems/844dfc9c-ed7a-5aeb-8f61-bb8366567a89
-- title:
--   Binary entropy and relative entropy in bits, M_r, the exponent E₀, the thresholds p_th of Lemma 20 and Eq. (34)
-- statement:
--   H(x) and D(a‖b) in bits, the latter with values in [0, +∞] (0 log 0 = 0, D(a‖0) = +∞ for a > 0); H̄(x) = H(min{x, 1/2}); M_r = ∑_{j≤r} C(n,j); p_eff = 2p_t(1−p_t), p_t = 2p/3; E₀ = min_{λ∈[α,α_seq]} (D(λ‖p_eff) − H̄(λ)) as an extended-real infimum; the threshold equation (C39) and condition (C40); the threshold p_th(α, α_seq, h, B, ν) defined as the supremum of the rates in (0, 3/4) satisfying (C40) (Lemma 20 proves it is the unique solution of (C39)); p^(3)_th, p^(2)_th, α^(3), α^(2) and p_th(γ, ν) of Eq. (34); the decay rate ν = limsup (1/n) log₂(1/ϵ), log₂ m = o(n) and admissible ξ (ξ ≥ 1, log ξ = o(n)).
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Table IV, p. 29; Eq. (23), p. 11; Eqs. (C3), (C23), pp. 49, 52; Lemma 20, p. 56; Eq. (34), p. 13

import Mathlib

/-!
# Oracle Distillation — entropies, binomial sums, exponents and distillation thresholds

R. Shen and S. Choi, *Oracle Distillation*, arXiv:2609.31596v1: Table IV (PDF 29), Eq. (23)
(PDF 11), Lemma 4 (PDF 31), Eqs. (C3), (C23) (PDF 49, 52), Lemma 20 (PDF 56), Corollaries 19.1,
19.2 (PDF 57-58), Eq. (34) (PDF 13).

All entropies and divergences are in bits. The binary relative entropy takes values in
`[0, +∞]` (`EReal`), with `0 · log 0 = 0` and `a log(a/0) = +∞` for `a > 0`; in particular
`D(a‖0) = +∞` for `a > 0` and `D(1‖b) = log₂(1/b)`.
-/

noncomputable section
open Filter Topology

namespace OracleDistill

/-- Binary entropy in bits, `H(x) = -x log₂ x - (1-x) log₂(1-x)`, `H(0) = H(1) = 0`
(Table IV, PDF 29). -/
def H2 (x : ℝ) : ℝ := Real.binEntropy x / Real.log 2

/-- Saturated binary entropy `H̄(x) = H(min{x, 1/2})` (Lemma 4, PDF 31). -/
def Hbar (x : ℝ) : ℝ := H2 (min x (1 / 2))

/-- One term `x log₂(x/y)` of the binary relative entropy, with `0 log(0/y) = 0` and
`x log(x/0) = +∞` for `x ≠ 0`. -/
def klTerm (x y : ℝ) : EReal :=
  if x = 0 then 0 else if y = 0 then ⊤ else ((x * Real.logb 2 (x / y) : ℝ) : EReal)

/-- Binary relative entropy in bits, `D(a‖b) = a log₂(a/b) + (1-a) log₂((1-a)/(1-b))`
(Table IV, PDF 29), for `a, b ∈ [0,1]`, with values in `[0, +∞]`. -/
def klB (a b : ℝ) : EReal := klTerm a b + klTerm (1 - a) (1 - b)

/-- Hamming ball size `M_r = ∑_{j=0}^{r} C(n, j)` (Eq. (23), PDF 11). -/
def Mr (n r : ℕ) : ℕ := ∑ j ∈ Finset.range (r + 1), n.choose j

/-- `2^{-x}` for `x ∈ (-∞, +∞]`, with `2^{-∞} = 0` (Eq. (C21), PDF 52). (`x = ⊥` does not occur.) -/
def exp2neg (x : EReal) : ℝ := if x = ⊤ then 0 else (2 : ℝ) ^ (-x.toReal)

/-- Effective index error rate `p_eff = 2 p_t (1 - p_t)`, `p_t = 2p/3` (Eq. (C3), PDF 49). -/
def peffOf (p : ℝ) : ℝ := 2 * (2 * p / 3) * (1 - 2 * p / 3)

/-- The exponent `E₀ = min_{λ ∈ [α, α_seq]} (D(λ‖p_eff) - H̄(λ))` (Eq. (C23), PDF 52), as an
infimum in `[-∞, +∞]` (it is `+∞` at `p_eff = 0` and a finite minimum for `p_eff ∈ (0, 1/2]`,
Lemma 22). -/
def E0 (peff α αseq : ℝ) : EReal :=
  ⨅ l ∈ Set.Icc α αseq, (klB l peff - ((Hbar l : ℝ) : EReal))

/-- The threshold equation (C39) at the error rate `p`: `min{B + E₀, D(α_seq‖p_eff)} = h + ν` with
`p_eff < α_seq`, where `p_eff` and `E₀` (over `[α, α_seq]`) are evaluated at `p` (Lemma 20, PDF 56). -/
def ThrSolves (α αseq h B ν p : ℝ) : Prop :=
  peffOf p < αseq ∧
    min ((B : EReal) + E0 (peffOf p) α αseq) (klB αseq (peffOf p)) = ((h + ν : ℝ) : EReal)

/-- Condition (C40) at the error rate `p`: `p_eff ≤ α_seq` and
`min{B + E₀, D(α_seq‖p_eff)} > h + ν` (Lemma 20, PDF 56). -/
def BelowThr (α αseq h B ν p : ℝ) : Prop :=
  peffOf p ≤ αseq ∧
    ((h + ν : ℝ) : EReal) < min ((B : EReal) + E0 (peffOf p) α αseq) (klB αseq (peffOf p))

/-- The threshold `p_th` of Lemma 20 (PDF 56), defined independently of the lemma as the supremum
of the error rates `p ∈ (0, 3/4)` satisfying (C40). Lemma 20 proves that, under its conditions,
this number is the unique solution of (C39) in `(0, 3/4)` and that (C40) characterizes `p < p_th`. -/
def thr (α αseq h B ν : ℝ) : ℝ :=
  sSup {p : ℝ | p ∈ Set.Ioo 0 (3 / 4) ∧ BelowThr α αseq h B ν p}

/-- `p^{(3)}_th(α, α_seq, ν)` (Eq. (C45), Corollary 19.1, PDF 57): the Lemma 20 threshold at
`h = H(α) + 2α`, `B = 6α + α² + H(2α)`. -/
def p3th (α αseq ν : ℝ) : ℝ := thr α αseq (H2 α + 2 * α) (6 * α + α ^ 2 + H2 (2 * α)) ν

/-- `p^{(2)}_th(α, α_seq, ν)` (Eq. (C48), Corollary 19.2, PDF 58): the Lemma 20 threshold at
`h = H(2α)`, `B = 2H(2α)`. -/
def p2th (α αseq ν : ℝ) : ℝ := thr α αseq (H2 (2 * α)) (2 * H2 (2 * α)) ν

/-- `α^{(3)}(γ)`: the largest `α ∈ (0, 0.16]` with `H(α) + 2α ≤ γ` (Eq. (34), PDF 13). -/
def alpha3 (γ : ℝ) : ℝ := sSup {α : ℝ | α ∈ Set.Ioc 0 (4 / 25) ∧ H2 α + 2 * α ≤ γ}

/-- `α^{(2)}(γ)`: the largest `α ∈ (0, 1/4)` with `H(2α) ≤ γ` (Eq. (34), PDF 13). -/
def alpha2 (γ : ℝ) : ℝ := sSup {α : ℝ | α ∈ Set.Ioo 0 (1 / 4) ∧ H2 (2 * α) ≤ γ}

/-- The distillation threshold (Eq. (34), PDF 13):
`p_th(γ, ν) = max{p^{(3)}_th(α^{(3)}, 1/2 - α^{(3)}, ν), p^{(2)}_th(α^{(2)}, 1, ν)}`. -/
def pth (γ ν : ℝ) : ℝ :=
  max (p3th (alpha3 γ) (1 / 2 - alpha3 γ) ν) (p2th (alpha2 γ) 1 ν)

/-! ## Asymptotic conventions (Sec. IV E, PDF 13; Sec. C 4, PDF 57) -/

/-- The decay rate `ν = limsup_{n→∞} (1/n) log₂(1/ϵ(n))` of a precision sequence, in `[-∞, +∞]`. -/
def decayRate (ϵ : ℕ → ℝ) : EReal :=
  limsup (fun n : ℕ => ((Real.logb 2 (1 / ϵ n) / n : ℝ) : EReal)) atTop

/-- `log₂ m = o(n)`. -/
def LogLittleO (m : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => Real.logb 2 (m n) / n) atTop (𝓝 0)

/-- An admissible subexponential factor: `ξ(n) ≥ 1` and `log ξ(n) = o(n)` (Eq. (30), PDF 12). -/
def AdmissibleXi (ξ : ℕ → ℝ) : Prop :=
  (∀ n, 1 ≤ ξ n) ∧ Tendsto (fun n : ℕ => Real.log (ξ n) / n) atTop (𝓝 0)

end OracleDistill


