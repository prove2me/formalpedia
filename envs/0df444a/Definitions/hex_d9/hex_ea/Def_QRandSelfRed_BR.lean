-- Prove2me | Definitions.hex_d9.hex_ea.Def_QRandSelfRed_BR
-- name    : QRandSelfRed_BR
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:24:32.450233+00:00
-- url     : https://prove2.me/theorems/d9eae024-0bd4-5b7d-b93f-5054e733dd3c
-- title:
--   BR samples, the sampling property of Lemma 3.1, certified lists, W_G, randomness tables and candidate lists ℒ_{G,Ω}(v) (pp. 12-14)
-- statement:
--   Section 3.1 and 3.3 (pp. 12-14). `goodSet M 𝒪` $=A=\{z:\mathcal O(z)=Mz\}$. A BR trial for $v$ is $a_1,\dots,a_t,b_1,\dots,b_{t-1}$ with $b_t=\sum_ia_i-\sum_{i<t}b_i-v$ (`brLast`), and `brSample` $=\mathrm{BR}(v)=\sum_i\mathcal O(a_i)-\sum_i\mathcal O(b_i)$. `BRSampling M 𝒪 ε t V` is the property Lemma 3.1 gives its subspace: for every $v\in V$, a uniform trial has all $2t$ points in $A$ with probability $\ge\varepsilon^{2t+1}$. A list $G=((g_i,h_i))_{i\le d}$ is `Certified` if $h_i=Mg_i$; $W_G=V+\mathrm{span}\{g_i\}$ (`WG`); $w_\alpha=\sum\alpha_ig_i$, $h_\alpha=\sum\alpha_ih_i$. A randomness table $\Omega$ for $G$ with $R$ trials holds the vectors $a_{\alpha,r,1..t}$, $b_{\alpha,r,1..t-1}$ ($\alpha\in\mathbb F^d$, $r\in[R]$), as one function on its index set; $b_{\alpha,r,t}(v)=\sum_ia_{\alpha,r,i}-\sum_{i<t}b_{\alpha,r,i}-(v-w_\alpha)$; `candList 𝒪 G Ω v` $=\mathcal L_{G,\Omega}(v)$ lists the $q^dR$ candidates $y_{\alpha,r}=\sum_i\mathcal O(a_{\alpha,r,i})-\sum_i\mathcal O(b_{\alpha,r,i}(v))+h_\alpha$ in a fixed enumeration of the pairs $(\alpha,r)$.
-- source:
--   Asadi, Hirahara, Shimizu, Improved Quantum Random Self-Reduction for Linear Problems, arXiv:2609.39823v1, Sections 3.1 and 3.3, p. 13

import Definitions.hex_67.hex_34.Def_QRandSelfRed_Basics

/-!
# Bogolyubov–Ruzsa samples, certified lists and candidate lists (Sections 3.1, 3.3)

arXiv:2609.39823v1, pp. 12-14.

* Good set `A = {z : 𝒪(z) = Mz}` (p. 12).
* BR self-correction sample (p. 13): `a_1..a_t, b_1..b_{t-1}` uniform and independent,
  `b_t := a_1 + … + a_t − b_1 − … − b_{t−1} − v`, `BR(v) := Σ_i 𝒪(a_i) − Σ_i 𝒪(b_i)`.
* `BRSampling 𝒪 M ε t V`: the sampling property that Lemma 3.1 (p. 12-13, quoted from
  [HS26, Lemma 5.5]) gives its subspace `V`: for every `v ∈ V`,
  `Pr[a_1, …, a_t, b_1, …, b_t ∈ A] ≥ ε^{2t+1}`.
* Certified list `G = ((g_1,h_1), …, (g_d,h_d))`: `h_i = M g_i` for all `i` (p. 14);
  `w_α = Σ α_i g_i`, `h_α = Σ α_i h_i` for `α ∈ 𝔽^d`; `W_G = V + span{g_1, …, g_d}`.
* Randomness table `Ω` for `G` (p. 14): independent uniform vectors `a_{α,r,1..t}`,
  `b_{α,r,1..t−1}` (`α ∈ 𝔽^d`, `r ∈ [R]`), stored as one function on the index set;
  `b_{α,r,t}(v) = Σ_i a_{α,r,i} − Σ_{i<t} b_{α,r,i} − (v − w_α)`;
  `y_{α,r} = Σ_i 𝒪(a_{α,r,i}) − Σ_i 𝒪(b_{α,r,i}(v)) + h_α`; the candidate list
  `ℒ_{G,Ω}(v)` lists the `q^d R` vectors `y_{α,r}` (in a fixed enumeration order of the pairs
  `(α, r)`, with multiplicity).
-/

namespace QRandSelfRed

open Matrix

variable {𝔽 : Type} [Field 𝔽] [Fintype 𝔽] [DecidableEq 𝔽] {n : ℕ}

/-- The good set `A = {z ∈ 𝔽^n : 𝒪(z) = Mz}` (p. 12). -/
def goodSet (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) :
    Set (Fin n → 𝔽) :=
  {z | O z = M *ᵥ z}

/-- The derived last point `b_t = a_1 + … + a_t − b_1 − … − b_{t−1} − v` of a BR trial. -/
def brLast {t : ℕ} (a : Fin t → Fin n → 𝔽) (b : Fin (t - 1) → Fin n → 𝔽) (v : Fin n → 𝔽) :
    Fin n → 𝔽 :=
  (∑ i, a i) - (∑ i, b i) - v

/-- The BR self-correction sample `BR(v) = Σ_{i≤t} 𝒪(a_i) − Σ_{i≤t} 𝒪(b_i)` for the trial
`(a, b)` (p. 13). -/
def brSample (O : (Fin n → 𝔽) → (Fin n → 𝔽)) {t : ℕ} (a : Fin t → Fin n → 𝔽)
    (b : Fin (t - 1) → Fin n → 𝔽) (v : Fin n → 𝔽) : Fin n → 𝔽 :=
  (∑ i, O (a i)) - ((∑ i, O (b i)) + O (brLast a b v))

/-- The sampling property of the subspace `V` supplied by Lemma 3.1 (pp. 12-13): for every
`v ∈ V`, a uniform BR trial for `v` has all `2t` points in the good set with probability at
least `ε^{2t+1}`. -/
def BRSampling (M : Matrix (Fin n) (Fin n) 𝔽) (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (ε : ℝ)
    (t : ℕ) (V : Submodule 𝔽 (Fin n → 𝔽)) : Prop :=
  ∀ v ∈ V,
    unifProb (fun ab : (Fin t → Fin n → 𝔽) × (Fin (t - 1) → Fin n → 𝔽) =>
      (∀ i, ab.1 i ∈ goodSet M O) ∧ (∀ i, ab.2 i ∈ goodSet M O) ∧
        brLast ab.1 ab.2 v ∈ goodSet M O) ≥ ε ^ (2 * t + 1)

/-- A list of input-output pairs `G = ((g_1,h_1), …, (g_d,h_d))` is certified if
`h_i = M g_i` for all `i` (p. 14). -/
def Certified (M : Matrix (Fin n) (Fin n) 𝔽) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) : Prop :=
  ∀ p ∈ G, p.2 = M *ᵥ p.1

/-- `W_G = V + span{g : (g, h) ∈ G}` (p. 14), the quotient dimension being
`dim W_G`. -/
def WG (V : Submodule 𝔽 (Fin n → 𝔽)) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) :
    Submodule 𝔽 (Fin n → 𝔽) :=
  V ⊔ Submodule.span 𝔽 {g | ∃ h, (g, h) ∈ G}

/-- `w_α = Σ_i α_i g_i`. -/
def wAlpha (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (α : Fin G.length → 𝔽) : Fin n → 𝔽 :=
  ∑ i, α i • (G.get i).1

/-- `h_α = Σ_i α_i h_i`. -/
def hAlpha (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) (α : Fin G.length → 𝔽) : Fin n → 𝔽 :=
  ∑ i, α i • (G.get i).2

/-- Index set of a randomness table for a list of length `d` with `R` trials: a pair
`(α, r)`, a slot (`inl i`: `a_{α,r,i}`, `i < t`; `inr i`: `b_{α,r,i}`, `i < t − 1`) and a
coordinate. -/
abbrev TabIdx (𝔽 : Type) (n d t R : ℕ) : Type :=
  (Fin d → 𝔽) × Fin R × (Fin t ⊕ Fin (t - 1)) × Fin n

/-- A BR randomness table (p. 14): all its field entries, i.e. the vectors
`a_{α,r,1..t}`, `b_{α,r,1..t−1}`. Uniform tables are uniform functions. -/
abbrev Table (𝔽 : Type) (n d t R : ℕ) : Type := TabIdx 𝔽 n d t R → 𝔽

/-- `a_{α,r,i}`. -/
def Table.a {d t R : ℕ} (Ω : Table 𝔽 n d t R) (α : Fin d → 𝔽) (r : Fin R) (i : Fin t) :
    Fin n → 𝔽 :=
  fun j => Ω (α, r, Sum.inl i, j)

/-- `b_{α,r,i}` for `i < t − 1`. -/
def Table.b {d t R : ℕ} (Ω : Table 𝔽 n d t R) (α : Fin d → 𝔽) (r : Fin R) (i : Fin (t - 1)) :
    Fin n → 𝔽 :=
  fun j => Ω (α, r, Sum.inr i, j)

/-- `b_{α,r,t}(v) = Σ_i a_{α,r,i} − Σ_{i<t} b_{α,r,i} − (v − w_α)`. -/
def tabLast (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ} (Ω : Table 𝔽 n G.length t R)
    (v : Fin n → 𝔽) (α : Fin G.length → 𝔽) (r : Fin R) : Fin n → 𝔽 :=
  brLast (Ω.a α r) (Ω.b α r) (v - wAlpha G α)

/-- The candidate `y_{α,r} = Σ_i 𝒪(a_{α,r,i}) − Σ_i 𝒪(b_{α,r,i}(v)) + h_α` (p. 14). -/
def candidate (O : (Fin n → 𝔽) → (Fin n → 𝔽)) (G : List ((Fin n → 𝔽) × (Fin n → 𝔽)))
    {t R : ℕ} (Ω : Table 𝔽 n G.length t R) (v : Fin n → 𝔽) (α : Fin G.length → 𝔽)
    (r : Fin R) : Fin n → 𝔽 :=
  brSample O (Ω.a α r) (Ω.b α r) (v - wAlpha G α) + hAlpha G α

/-- The fixed enumeration of the pairs `(α, r) ∈ 𝔽^d × [R]`. -/
noncomputable def pairList (d R : ℕ) : List ((Fin d → 𝔽) × Fin R) :=
  (Finset.univ : Finset ((Fin d → 𝔽) × Fin R)).toList

/-- The candidate list `ℒ_{G,Ω}(v) = (y_{α,r})_{α ∈ 𝔽^d, r ∈ [R]}` (p. 14), of length
`K = q^d R`. -/
noncomputable def candList (O : (Fin n → 𝔽) → (Fin n → 𝔽))
    (G : List ((Fin n → 𝔽) × (Fin n → 𝔽))) {t R : ℕ} (Ω : Table 𝔽 n G.length t R)
    (v : Fin n → 𝔽) : List (Fin n → 𝔽) :=
  (pairList G.length R).map (fun p => candidate O G Ω v p.1 p.2)

end QRandSelfRed


