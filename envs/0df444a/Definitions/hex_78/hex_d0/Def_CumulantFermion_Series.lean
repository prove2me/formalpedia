-- Prove2me | Definitions.hex_78.hex_d0.Def_CumulantFermion_Series
-- name    : CumulantFermion_Series
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:44:33.542685+00:00
-- url     : https://prove2.me/theorems/78d07d99-7c1f-5044-88a6-67a3eac01fe8
-- title:
--   Dyson and cumulant terms, $\Xi_s$, $\hat\Xi_s$, $\Xi^O_s$, $\hat\Xi^O_s$, $R$-good paths (Definition 6), the lattice $\Lambda\times\{\uparrow,\downarrow\}$ and its distance (Definition 3)
-- statement:
--   The $s$-th Dyson term $((-1)^s/s!)\sum_{P_1..P_s}v_{P_1}\cdots v_{P_s}\int_{[0,\beta]^s}E\,d\tau$ and cumulant term $((-1)^s/s!)\sum v\cdots v\int E_c\,d\tau$; its absolute size $(1/s!)\sum|v\cdots v|\int|E_c|$. $\Xi_s=((-1)^s/s!)\sum_{T}\int_{[0,\beta]^s}\sum_{P_1..P_s}v\cdots v\cdot(\text{tree term of }T)\,d\tau$ and $\hat\Xi_s$ the same over $R$-good paths only ($\mathrm{dist}(P_i,P_j)\le R$ on every edge, with $\mathrm{dist}(P,Q)$ the minimum distance between their sites). For an observable $O=\Psi_{P^*}$ and $s=n+1$: $\Xi^O_s=((-1)^{s-1}/(\beta(s-1)!))\sum_{P_2..P_s}v_{P_2}\cdots v_{P_s}\int_{[0,\beta]^s}E_c(\{P_i,\tau_i\})\,d\tau$ with $P_1=P^*$ (cumulant form, p. 30); its tree form (35) and the truncation $\hat\Xi^O_s$ to $R$-good paths from $P^*$. The lattice modes are $\Lambda\times\{\uparrow,\downarrow\}$ for a finite $\Lambda\subset\mathbb Z^d$ with $\mathrm{dist}(a,b)=\sum_k|x_a(k)-x_b(k)|$.
--
--   **Formalization Note** The tree forms use the corrected tree terms of Theorem 4.4. The distance of Definition 3 (graph distance on the lattice) is read as the $\ell^1$ distance of $\mathbb Z^d$, as the proofs of Lemmas 3.8, 3.9, 4.14 count lattice spheres of $\mathbb Z^d$.
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Eq. (10), (14), Definition 3, Definition 6, Eq. (30), (35), pp. 11–13, 23, 26, 30–32

import Definitions.hex_41.hex_53.Def_CumulantFermion_Tree

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The imaginary-time box `[0, β]^s`. -/
def tBox (s : ℕ) (β : ℝ) : Set (Fin s → ℝ) := Set.Icc (0 : Fin s → ℝ) (fun _ => β)

/-! ## The cumulant and Dyson series (Sections 2.1, 2.2) -/

/-- The `s`-th order term of the Dyson series (10):
`((−1)^s / s!) Σ_{P_1,…,P_s ∈ 𝒫} v_{P_1}⋯v_{P_s} ∫_{[0,β]^s} ⟨T(Ψ_{P_1}(τ_1)⋯Ψ_{P_s}(τ_s))⟩₀ dτ`
(arXiv:2512.12010v2, Eq. (10), p. 11; Lemma 4.8, p. 47). -/
def dysonTerm (β : ℝ) (h : Matrix Ω Ω ℂ) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ)
    (s : ℕ) : ℂ :=
  ((-1 : ℂ) ^ s / (s.factorial : ℂ)) *
    ∑ p : Fin s → ι, (∏ i, v (p i)) * ∫ τ in tBox s β, Emom β h (P ∘ p) τ Finset.univ

/-- The `s`-th order term of the cumulant expansion (14):
`((−1)^s / s!) Σ_{P_1,…,P_s ∈ 𝒫} v_{P_1}⋯v_{P_s} ∫_{[0,β]^s} E_c({P_i, τ_i}_{i∈[s]}) dτ`
(arXiv:2512.12010v2, Eq. (14), p. 13). -/
def cumulantTerm (β : ℝ) (h : Matrix Ω Ω ℂ) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ)
    (s : ℕ) : ℂ :=
  ((-1 : ℂ) ^ s / (s.factorial : ℂ)) *
    ∑ p : Fin s → ι, (∏ i, v (p i)) * ∫ τ in tBox s β, Ecum β h (P ∘ p) τ Finset.univ

/-- The absolute size of the `s`-th order term bounded in Theorem 3.1:
`(1/s!) Σ_{P_1,…,P_s ∈ 𝒫} |v_{P_1}⋯v_{P_s}| ∫_{[0,β]^s} |E_c({P_i, τ_i}_{i∈[s]})| dτ`
(arXiv:2512.12010v2, Theorem 3.1, p. 15). -/
def cumulantAbs (β : ℝ) (h : Matrix Ω Ω ℂ) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ)
    (s : ℕ) : ℝ :=
  (1 / (s.factorial : ℝ)) *
    ∑ p : Fin s → ι, ‖∏ i, v (p i)‖ * ∫ τ in tBox s β, ‖Ecum β h (P ∘ p) τ Finset.univ‖

/-! ## R-good paths (Definition 6) -/

/-- The sites `P⁺ ∪ P⁻` of a term, as a set of modes (Definition 3: the distance of lists is that of
the associated sets). -/
def Term.sites (P : Term Ω) : Finset Ω :=
  Finset.univ.image P.plus ∪ Finset.univ.image P.minus

/-- `dist(P, Q) ≤ R` for a distance `dist` on the modes, where `dist(P, Q) = min_{a ∈ P, b ∈ Q} dist(a, b)`
(arXiv:2512.12010v2, Definition 3, p. 13): some site of `P` and some site of `Q` are within `R`. -/
def WithinR (dist : Ω → Ω → ℝ) (R : ℝ) (P Q : Term Ω) : Prop :=
  ∃ a ∈ P.sites, ∃ b ∈ Q.sites, dist a b ≤ R

/-- `P_1, …, P_s` is an `R`-good path of the tree `T`: `dist(P_i, P_j) ≤ R` for every edge `(i, j) ∈ T`
(arXiv:2512.12010v2, Definition 6, p. 26). -/
def IsRGood (dist : Ω → Ω → ℝ) (R : ℝ) {s : ℕ} (T : SimpleGraph (Fin s)) (Q : Fin s → Term Ω) :
    Prop :=
  ∀ i j, T.Adj i j → WithinR dist R (Q i) (Q j)

/-! ## Tree-form series terms Ξ_s, Ξ̂_s, Ξ^O_s, Ξ̂^O_s (corrected tree convention) -/

/-- `Ξ_s`, the `s`-th order term of the tree-determinant form of the cumulant expansion:
`((−1)^s/s!) Σ_{T ∈ 𝒯([s])} ∫_{[0,β]^s} dτ Σ_{P_1..P_s} v_{P_1}⋯v_{P_s} Σ_{χ ∈ 𝒜(T)} α Π g h_τ`
(arXiv:2512.12010v2, p. 23), with the corrected tree terms `treeSum` of Theorem 4.4. -/
def XiS (β : ℝ) (h : Matrix Ω Ω ℂ) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ) (s : ℕ) :
    ℂ :=
  ((-1 : ℂ) ^ s / (s.factorial : ℂ)) *
    ∑ T : TreeOn s, ∫ τ in tBox s β,
      ∑ p : Fin s → ι, (∏ i, v (p i)) * treeSum β h (P ∘ p) τ T.1

open Classical in
/-- `Ξ̂_s`, the truncation of `Ξ_s` to `R`-good paths (arXiv:2512.12010v2, Eq. (30), p. 26). -/
def XiHatS (β : ℝ) (h : Matrix Ω Ω ℂ) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ)
    (dist : Ω → Ω → ℝ) (R : ℝ) (s : ℕ) : ℂ :=
  ((-1 : ℂ) ^ s / (s.factorial : ℂ)) *
    ∑ T : TreeOn s, ∫ τ in tBox s β,
      ∑ p ∈ Finset.univ.filter (fun p : Fin s → ι => IsRGood dist R T.1 (P ∘ p)),
        (∏ i, v (p i)) * treeSum β h (P ∘ p) τ T.1

/-- `Ξ^O_{n+1}` in cumulant form, for the observable `O = Ψ_{P*}`:
`((−1)^{s−1} / (β (s−1)!)) Σ_{P_1 = P*, P_2,…,P_s ∈ 𝒫} v_{P_2}⋯v_{P_s} ∫_{[0,β]^s} E_c({P_i, τ_i}) dτ`
with `s = n + 1` (arXiv:2512.12010v2, display on p. 30, second line). -/
def XiO (β : ℝ) (h : Matrix Ω Ω ℂ) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ)
    (Ps : Term Ω) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n / ((β : ℂ) * (n.factorial : ℂ))) *
    ∑ q : Fin n → ι, (∏ i, v (q i)) *
      ∫ τ in tBox (n + 1) β, Ecum β h (Fin.cons Ps (P ∘ q)) τ Finset.univ

/-- `Ξ^O_{n+1}` in tree form, Eq. (35) with the corrected tree terms:
`((−1)^{s−1}/(β(s−1)!)) Σ_T ∫ dτ Σ_{P_1 = P*, P_2..P_s} v_{P_2}⋯v_{P_s} Σ_χ α Π g h_τ`, `s = n + 1`
(arXiv:2512.12010v2, Eq. (35), p. 31). -/
def XiOtree (β : ℝ) (h : Matrix Ω Ω ℂ) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ)
    (Ps : Term Ω) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n / ((β : ℂ) * (n.factorial : ℂ))) *
    ∑ T : TreeOn (n + 1), ∫ τ in tBox (n + 1) β,
      ∑ q : Fin n → ι, (∏ i, v (q i)) * treeSum β h (Fin.cons Ps (P ∘ q)) τ T.1

open Classical in
/-- `Ξ̂^O_{n+1}`: `Ξ^O_{n+1}` (tree form) restricted to `(P_2, …, P_s)` such that `P*, P_2, …, P_s` is an
`R`-good path (arXiv:2512.12010v2, p. 32). -/
def XiOhat (β : ℝ) (h : Matrix Ω Ω ℂ) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ)
    (Ps : Term Ω) (dist : Ω → Ω → ℝ) (R : ℝ) (n : ℕ) : ℂ :=
  ((-1 : ℂ) ^ n / ((β : ℂ) * (n.factorial : ℂ))) *
    ∑ T : TreeOn (n + 1), ∫ τ in tBox (n + 1) β,
      ∑ q ∈ Finset.univ.filter
          (fun q : Fin n → ι => IsRGood dist R T.1 (Fin.cons Ps (P ∘ q) : Fin (n + 1) → Term Ω)),
        (∏ i, v (q i)) * treeSum β h (Fin.cons Ps (P ∘ q)) τ T.1

/-! ## The lattice (Section 2, Definition 3) -/

/-- The modes `Ω = Λ × {↑, ↓}` of a finite lattice `Λ ⊂ ℤ^d`; the spin is `Fin 2` (`0 = ↑`, `1 = ↓`)
(arXiv:2512.12010v2, Section 2, p. 10). -/
abbrev LatMode {d : ℕ} (Λ : Finset (Fin d → ℤ)) : Type := ↥Λ × Fin 2

/-- The distance `dist(a, b)` of two modes: the graph (ℓ¹) distance `Σ_k |x_a(k) − x_b(k)|` of their sites
in `ℤ^d`, independent of the spins (arXiv:2512.12010v2, Definition 3, p. 13). -/
def modeDist {d : ℕ} {Λ : Finset (Fin d → ℤ)} (a b : LatMode Λ) : ℝ :=
  ((∑ k, (a.1.1 k - b.1.1 k).natAbs : ℕ) : ℝ)

end CumulantFermion


