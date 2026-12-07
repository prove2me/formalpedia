-- Prove2me | Definitions.hex_03.hex_d0.Def_ShortPathDequant_CSP
-- name    : ShortPathDequant_CSP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:49.411486+00:00
-- url     : https://prove2.me/theorems/03d02488-0cfd-5221-8481-939e0aadab84
-- title:
--   Weighted MAX-$k$-CSP, the local-Lipschitz objects, and the algorithms of Theorem 4.5 and Appendix C
-- statement:
--   A **weighted MAX-$k$-CSP instance** on $x_1,\dots,x_n\in\{-1,1\}$ has constraints $j\in[m]$. Constraint $j$ consists of a variable set $\mathrm{vars}(j)\subseteq[n]$ of size $k_j\le k$, a weight $w_j\in\mathbb Q_{>0}$, and a nontrivial predicate $P_j$ on the assignments of $\mathrm{vars}(j)$. With $s_j=|P_j^{-1}(1)|\in[1,2^{k_j}-1]$, the centered contribution of constraint $j$ is $C_j(x)=-w_j$ if $j$ is satisfied and $C_j(x)=\frac{s_j}{2^{k_j}-s_j}w_j$ otherwise, and $H=\sum_jC_j$.
--
--   The parameters of Section 3.2 are
--   $$W=\sum_jw_j,\quad d_i=\sum_{j:\,i\in\mathrm{vars}(j)}w_j,\quad \Sigma=\sum_id_i,\quad d_{\mathrm{avg}}=\frac{\Sigma}{n},\quad D=\frac{n\sum_id_i^2}{\Sigma^2},$$
--   $$\Lambda_j=\frac{2^{k_j}}{2^{k_j}-s_j},\quad \Lambda_{\max}=\max_j\Lambda_j,\quad L_{\mathrm{light}}=\{i:d_i\le2d_{\mathrm{avg}}\},$$
--   $$\theta_\eta=\frac{\eta|H_{\min}|}{\Lambda_{\max}\Sigma},\quad r^{\mathrm{lip}}_\eta=\Bigl\lfloor\frac{\eta|H_{\min}|}{2\Lambda_{\max}d_{\mathrm{avg}}}\Bigr\rfloor,\quad S^{\mathrm{lip}}_\eta=B_{\mathrm{light}}(x^*,r^{\mathrm{lip}}_\eta),$$
--   $$\gamma_\eta=\frac{2(1-\eta)^2}{\ln2}\cdot\frac1{\Lambda_{\max}^2D}\Bigl(\frac{|H_{\min}|}{\Sigma}\Bigr)^2,\qquad c=\min\{\gamma_\eta,\tfrac12h(\theta_\eta)\}.$$
--   Appendix C replaces $H_{\min}$ by a candidate bound $U$. This gives $r_\eta(U)$, $c^{\mathrm{ball}}_\eta(U)=\frac12h\bigl(\frac{\eta|U|}{\Lambda_{\max}\Sigma}\bigr)$, $c^{\mathrm{tail}}_\eta(U)$, $c_\eta(U)=\min\{c^{\mathrm{ball}}_\eta(U),c^{\mathrm{tail}}_\eta(U)\}$, $V_U=|B_{\mathrm{light}}(x,r_\eta(U))|$ and $T_{\max}(U)=2^{(1-c^{\mathrm{tail}}_\eta(U))n}$.
--
--   The module defines three algorithms.
--
--   1. **Theorem 4.5** (given $H_{\min}$). Rejection-sample a uniform point $x$ of $T_\eta$, enumerate $B_{\mathrm{light}}(x,r^{\mathrm{lip}}_\eta)$, and stop at a point of value $H_{\min}$.
--   2. **$\mathrm{SearchBounded}(U,\delta)$.** Sample $N=\lceil(2^n/V_U)\ln(2/\delta)\rceil$ uniform points and retain those with $H\le(1-\eta)U$. Return NULL if more than $\lceil(2/\delta)NT_{\max}(U)/2^n\rceil$ are retained. Otherwise search $B_{\mathrm{light}}(x,r_\eta(U))$ around every retained point, and return a minimum-energy point found if its value is at most $U$, NULL otherwise. Steps: $N$ evaluations, plus the enumerated points.
--   3. **Theorem C.3.** Run the loop $r=R_\eta,\dots,1$ with $B_\eta=\eta/(2\Lambda_{\max}d_{\mathrm{avg}})$, $R_\eta=\lfloor B_\eta W\rfloor$ and $U_r=-r/B_\eta$. Stage $r$ calls $\mathrm{SearchBounded}(U_r,\delta)$ on fresh samples. When every stage returns NULL, fall back to exhaustive search over $\{-1,1\}^n$, at a cost of $2^n$ evaluations.
--
--   The last two algorithms never read $H_{\min}$.
--
--   These are the objects of the local-Lipschitz regime and of the mission's goal.
--
--   **Formalization Note** A local predicate is a Boolean function on assignments of the variable set $\mathrm{vars}(j)$, which identifies $\{-1,1\}^{k_j}$ with the assignments of $\mathrm{vars}(j)$. $\Lambda_{\max}$ is a real supremum over the finitely many constraints, equal to the maximum when $m\ge1$. The theorems that divide by $\Sigma$ assume $m\ge1$. $V_U$ is computed at the centre $(1,\dots,1)$, because the size of a restricted ball does not depend on its centre. The $\mathrm{argmin}$ choices are arbitrary minimizers.
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Section 3.2 (pp. 15–17), Section 4.2 (pp. 20–21), Appendix C (pp. 36–39), p. 15–39 (PDF 17–41)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

/-!
# Weighted MAX-k-CSP, the local-Lipschitz objects and the algorithms of Theorem 4.5 and Appendix C

Le Gall and Tamaki, *Dequantizing Short-Path Quantum Algorithms*, arXiv:2604.12131v1,
Section 3.2 (pp. 15–17, PDF 17–19), Section 4.2 (pp. 20–21, PDF 22–23) and Appendix C
(pp. 36–39, PDF 38–41).
-/

noncomputable section

namespace ShortPathDequant

open Finset

/-- A weighted MAX-k-CSP instance on the variables `x_1, …, x_n ∈ {−1, 1}` (p. 15): constraints
`j ∈ [m]`, each with a set `vars(j) ⊆ [n]` of `k_j ≤ k` variables, a positive rational weight
`w_j`, and a nontrivial local predicate `P_j : {−1, 1}^{vars(j)} → {0, 1}` (satisfied by at least
one and violated by at least one local assignment, i.e. `s_j ∈ [1, 2^{k_j} − 1]`). -/
structure WCSP (n k : ℕ) where
  /-- The number `m` of constraints. -/
  m : ℕ
  /-- The variable set `vars(j)` of constraint `j`. -/
  vars : Fin m → Finset (Fin n)
  /-- The arity `k_j = |vars(j)|` is at most `k`. -/
  arity_le : ∀ j, (vars j).card ≤ k
  /-- The weight `w_j`. -/
  w : Fin m → ℚ
  /-- Weights are positive. -/
  w_pos : ∀ j, 0 < w j
  /-- The local predicate `P_j` on assignments of `vars(j)` (`true` = satisfied). -/
  P : (j : Fin m) → ((vars j) → Bool) → Bool
  /-- `P_j` is nontrivial: `1 ≤ s_j ≤ 2^{k_j} − 1`. -/
  nontrivial : ∀ j, (∃ a, P j a = true) ∧ (∃ a, P j a = false)

namespace WCSP

variable {n k : ℕ} (I : WCSP n k)

/-- The arity `k_j = |vars(j)|`. -/
def arity (j : Fin I.m) : ℕ := (I.vars j).card

/-- `s_j = |P_j^{-1}(1)|`, the number of satisfying local assignments. -/
def numSat (j : Fin I.m) : ℕ := (univ.filter fun a => I.P j a = true).card

/-- The restriction of `x` to the variables of constraint `j`. -/
def localAssign (x : Cube n) (j : Fin I.m) : (I.vars j) → Bool := fun i => x i

/-- The centered contribution `C_j(x) = −w_j` if constraint `j` is satisfied by `x`, and
`s_j w_j / (2^{k_j} − s_j)` if it is violated (p. 15). -/
def C (j : Fin I.m) (x : Cube n) : ℝ :=
  if I.P j (I.localAssign x j) = true then -(I.w j : ℝ)
  else (I.numSat j : ℝ) / (2 ^ I.arity j - I.numSat j) * I.w j

/-- The centered objective `H(x) = Σ_j C_j(x)`. -/
def H (x : Cube n) : ℝ := ∑ j, I.C j x

/-- The total weight `W = Σ_j w_j`. -/
def W : ℝ := ∑ j, (I.w j : ℝ)

/-- The weighted degree `d_i = Σ_{j : i ∈ vars(j)} w_j`. -/
def deg (i : Fin n) : ℝ := ∑ j ∈ univ.filter (fun j => i ∈ I.vars j), (I.w j : ℝ)

/-- The total incident weight `Σ = Σ_i d_i = Σ_j k_j w_j`. -/
def Sigma : ℝ := ∑ i, I.deg i

/-- The average weighted degree `d_avg = Σ / n`. -/
def davg : ℝ := I.Sigma / n

/-- The irregularity parameter `D = n Σ_i d_i² / Σ²`. -/
def D : ℝ := n * (∑ i, I.deg i ^ 2) / I.Sigma ^ 2

/-- `Λ_j = 2^{k_j} / (2^{k_j} − s_j)`. -/
def Lambda (j : Fin I.m) : ℝ := 2 ^ I.arity j / (2 ^ I.arity j - I.numSat j)

/-- `Λ_max = max_j Λ_j` (a finite maximum for `m ≥ 1`; `0` when `m = 0`). -/
def LambdaMax : ℝ := ⨆ j, I.Lambda j

/-- The light coordinates `L_light = {i : d_i ≤ 2 d_avg}` (p. 17). -/
def light : Finset (Fin n) := univ.filter fun i => I.deg i ≤ 2 * I.davg

/-- `θ_η = η |H_min| / (Λ_max Σ)` (p. 17). -/
def theta (η : ℝ) : ℝ := η * |Hmin I.H| / (I.LambdaMax * I.Sigma)

/-- `r^lip_η = ⌊η |H_min| / (2 Λ_max d_avg)⌋` (p. 17). -/
def rLip (η : ℝ) : ℕ := ⌊η * |Hmin I.H| / (2 * I.LambdaMax * I.davg)⌋₊

/-- The local-Lipschitz successful set `S^lip_η = B_light(x*, r^lip_η)` around the optimum `x*`
(p. 17). -/
def lipSuccessfulSet (η : ℝ) (xstar : Cube n) : Finset (Cube n) :=
  restrictedBall I.light xstar (I.rLip η)

/-! ### Appendix C: candidate upper bounds `U` -/

/-- `r_η(U) = ⌊η |U| / (2 Λ_max d_avg)⌋` (p. 37). -/
def rU (η U : ℝ) : ℕ := ⌊η * |U| / (2 * I.LambdaMax * I.davg)⌋₊

/-- `c^ball_η(U) = ½ h(η |U| / (Λ_max Σ))` (p. 37). -/
def cBall (η U : ℝ) : ℝ := h (η * |U| / (I.LambdaMax * I.Sigma)) / 2

/-- `c^tail_η(U) = (2(1 − η)²/ln 2) · (1/(Λ_max² D)) · (|U|/Σ)²` (p. 37). -/
def cTail (η U : ℝ) : ℝ :=
  2 * (1 - η) ^ 2 / Real.log 2 * (1 / (I.LambdaMax ^ 2 * I.D)) * (|U| / I.Sigma) ^ 2

/-- `c_η(U) = min{c^ball_η(U), c^tail_η(U)}` (p. 37). -/
def cU (η U : ℝ) : ℝ := min (I.cBall η U) (I.cTail η U)

/-- The threshold exponent `γ_η = (2(1 − η)²/ln 2) · (1/(Λ_max² D)) · (|H_min|/Σ)²` (p. 20). -/
def gamma (η : ℝ) : ℝ :=
  2 * (1 - η) ^ 2 / Real.log 2 * (1 / (I.LambdaMax ^ 2 * I.D)) * (|Hmin I.H| / I.Sigma) ^ 2

/-- The exponent `c = min{γ_η, ½ h(θ_η)}` of Theorem 4.5 (p. 21); it equals `c⋆_η = c_η(H_min)`
of Appendix C. -/
def c (η : ℝ) : ℝ := min (I.gamma η) (h (I.theta η) / 2)

/-! ### The algorithm of Theorem 4.5 (given `H_min`) -/

open Classical in
/-- The algorithm of Theorem 4.5 as a rejection-sampling conditioning-and-search process: a raw
uniform sample `x` is accepted when `H(x) ≤ (1 − η) H_min`, and `B_light(x, r^lip_η)` is enumerated,
stopping at a point `y` with `H(y) = H_min`. Steps: one per raw sample (evaluation of `H` and test),
one per enumerated point. The algorithm reads the instance, `η` and `H_min`. -/
def lipSteps (η : ℝ) (z : ℕ → Cube n) : ENNReal :=
  rsSteps (thresholdSet I.H η) (fun x => restrictedBall I.light x (I.rLip η))
    (fun y => decide (I.H y = Hmin I.H)) 1
    (fun x => ((restrictedBall I.light x (I.rLip η)).card : ENNReal)) z

open Classical in
/-- The output of the algorithm of Theorem 4.5 on the raw samples `z`. -/
def lipOutput (η : ℝ) (z : ℕ → Cube n) : Option (Cube n) :=
  rsOutput (thresholdSet I.H η) (fun x => restrictedBall I.light x (I.rLip η))
    (fun y => decide (I.H y = Hmin I.H)) z

/-! ### `SearchBounded(U, δ)` (Proposition C.2) -/

/-- `V_U = |B_light(x, r_η(U))|`, the common size of the restricted balls of radius `r_η(U)`
(computed at the centre `(1, …, 1)`; it does not depend on the centre). -/
def VU (η U : ℝ) : ℕ := (restrictedBall I.light (fun _ => false) (I.rU η U)).card

/-- `T_max(U) = 2^{(1 − c^tail_η(U)) n}`. -/
def Tmax (η U : ℝ) : ℝ := 2 ^ ((1 - I.cTail η U) * n)

/-- The sample size `N = ⌈(2^n / V_U) ln(2/δ)⌉` of `SearchBounded(U, δ)`. -/
def sbN (η U δ : ℝ) : ℕ := ⌈(2 ^ n / (I.VU η U : ℝ)) * Real.log (2 / δ)⌉₊

/-- The retention cap `⌈(2/δ) N T_max(U) / 2^n⌉` of `SearchBounded(U, δ)`. -/
def sbCap (η U δ : ℝ) : ℕ := ⌈(2 / δ) * I.sbN η U δ * I.Tmax η U / 2 ^ n⌉₊

open Classical in
/-- The indices `i < N` of the sampled points with `H(z_i) ≤ (1 − η) U` (the set `K`, with
multiplicity). -/
def sbRetained (η U δ : ℝ) (z : ℕ → Cube n) : Finset ℕ :=
  (range (I.sbN η U δ)).filter fun i => I.H (z i) ≤ (1 - η) * U

open Classical in
/-- The points found by the searches of `B_light(z_i, r_η(U))` for the retained samples. -/
def sbFound (η U δ : ℝ) (z : ℕ → Cube n) : Finset (Cube n) :=
  (I.sbRetained η U δ z).biUnion fun i => restrictedBall I.light (z i) (I.rU η U)

open Classical in
/-- `SearchBounded(U, δ)` on the samples `z 0, z 1, …` (p. 37): sample `N` points; let `K` be those
with `H(x) ≤ (1 − η) U`; if `|K|` exceeds the cap return `NULL`; otherwise search
`B_light(x, r_η(U))` for every `x ∈ K` and return a minimum-energy point `y` found if
`H(y) ≤ U`, `NULL` otherwise. -/
def searchBounded (η U δ : ℝ) (z : ℕ → Cube n) : Option (Cube n) :=
  if I.sbCap η U δ < (I.sbRetained η U δ z).card then none
  else if hf : (I.sbFound η U δ z).Nonempty then
    if I.H ((I.sbFound η U δ z).exists_min_image I.H hf).choose ≤ U then
      some ((I.sbFound η U δ z).exists_min_image I.H hf).choose
    else none
  else none

open Classical in
/-- Steps of `SearchBounded(U, δ)`: `N` evaluations of `H`, plus (when the cap is not exceeded) one
step per enumerated point of every searched restricted ball. -/
def searchBoundedSteps (η U δ : ℝ) (z : ℕ → Cube n) : ℕ :=
  I.sbN η U δ +
    if I.sbCap η U δ < (I.sbRetained η U δ z).card then 0
    else ∑ i ∈ I.sbRetained η U δ z, (restrictedBall I.light (z i) (I.rU η U)).card

/-! ### The candidate-bound loop with exhaustive fallback (Theorem C.3) -/

/-- `B_η = η / (2 Λ_max d_avg)` (p. 39). -/
def Bη (η : ℝ) : ℝ := η / (2 * I.LambdaMax * I.davg)

/-- `R_η = ⌊B_η W⌋` (p. 39). -/
def Rη (η : ℝ) : ℕ := ⌊I.Bη η * I.W⌋₊

/-- The candidate bounds `U_r = −r / B_η`, `r = 1, …, R_η` (p. 39). -/
def Ucand (η : ℝ) (r : ℕ) : ℝ := -(r : ℝ) / I.Bη η

/-- The halting stage of the loop `r = R_η, …, 1` running `SearchBounded(U_r, δ)` on the fresh
samples `z r 0, z r 1, …` of stage `r`. -/
def loopStage (η δ : ℝ) (z : ℕ → ℕ → Cube n) : Option ℕ :=
  descStage (I.Rη η) fun r => I.searchBounded η (I.Ucand η r) δ (z r)

/-- The output of the algorithm of Theorem C.3: the output of the halting stage, or, when every
stage returns `NULL`, a minimizer of `H` found by exhaustive search over `{−1, 1}^n`. -/
def loopOutput (η δ : ℝ) (z : ℕ → ℕ → Cube n) : Option (Cube n) :=
  match I.loopStage η δ z with
  | some r => I.searchBounded η (I.Ucand η r) δ (z r)
  | none => some (univ.exists_min_image I.H univ_nonempty).choose

/-- Steps of the algorithm of Theorem C.3: the steps of the executed stages, plus `2^n` evaluations
for the exhaustive fallback when every stage returns `NULL`. -/
def loopSteps (η δ : ℝ) (z : ℕ → ℕ → Cube n) : ℕ :=
  descCost (I.Rη η) (fun r => I.searchBounded η (I.Ucand η r) δ (z r))
      (fun r => I.searchBoundedSteps η (I.Ucand η r) δ (z r)) +
    if I.loopStage η δ z = none then 2 ^ n else 0

end WCSP

end ShortPathDequant


