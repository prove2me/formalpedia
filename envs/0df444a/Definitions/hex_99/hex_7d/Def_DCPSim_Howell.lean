-- Prove2me | Definitions.hex_99.hex_7d.Def_DCPSim_Howell
-- name    : DCPSim_Howell
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:01:31.323601+00:00
-- url     : https://prove2.me/theorems/997da808-e321-5dcf-be77-3d4ca0174a4e
-- title:
--   Howell normal form, canonical remainders, the embedding $\iota$ and the canonical representation of a DCP subgroup
-- statement:
--   * Howell normal form of $N\le\mathbb Z_m^d$ (Definition D.1): nonzero rows $h_1,\dots,h_r$ generating $N$, first nonzero entry of $h_i$ in column $j_i$ with $j_1<\cdots<j_r$; each pivot $p_i=H_{i,j_i}$ a positive divisor of $m$; $0\le H_{\ell,j_i}<p_i$ for $\ell<i$; and $\{a\in N:a_1=\cdots=a_{j-1}=0\}=\mathrm{span}\{h_i:j_i\ge j\}$ for every $j$ (D.8).
--   * Reduced vectors $0\le a_{j_i}<p_i$ (D.10) and the successive reduction $a\mapsto a-q_ih_i$, $a_{j_i}=q_ip_i+t_i$ (D.11).
--   * $d=1+n+\binom n2$ and $\iota(\omega_8^kD(s,M))=(k,2s,(4M_{ab})_{a<b})\in\mathbb Z_8^d$, pairs in lexicographic order (4.22); $\iota(\Delta(G))\le\mathbb Z_8^d$.
--   * The canonical representation of $G\le D_n$ (Definition 12): the ordered basis $x^{(1)},\dots,x^{(r)}$ of $X(G)$ in row-reduced echelon form, the Howell normal form $H$ of $\iota(\Delta(G))$, and the lifts $h_j=D_jX(x^{(j)})\in G$ with $\iota(D_j)$ reduced with respect to $H$, i.e. $\iota(D_j)=\mathrm{rem}_H(\iota(D_j))$.
--
--   **Formalization Note** Elements of $\mathbb Z_m$ are compared through their representatives in $\{0,\dots,m-1\}$, as the source fixes. A Howell normal form is a list of (row, pivot column) pairs; the canonical representation is a relation `IsCanonRep G R` (Proposition 6 states that each $G$ has exactly one).
-- source:
--   Cercelescu, Koch, Pesah, Polynomial-time simulation of non-Clifford quantum error correction, arXiv:2610.06811v1, Eq. (4.22), p. 9; Definition 12, p. 10; Definition D.1 and Lemma D.1, Eqs. (D.10)-(D.17), pp. 35-37

import Mathlib
import Definitions.hex_be.hex_a0.Def_DCPSim_Basic
import Definitions.hex_5a.hex_d8.Def_DCPSim_Groups
import Definitions.hex_ab.hex_c4.Def_DCPSim_Stab

namespace DCPSim

/-!
# Howell normal form, canonical remainders, the embedding `ι` and the canonical representation

arXiv:2610.06811v1, Eq. (4.22) (p. 9), Definition 12 (p. 10), Definition D.1 and Lemma D.1
(pp. 35–36), Eqs. (D.13)–(D.17).

Elements of `ℤ_m` are represented by the integers `{0, …, m−1}` (`ZMod.val`), as in the source.

* `IsHowellNF N H`: the list `H` of rows `hᵢ` with their pivot columns `jᵢ` is a Howell normal
  form of the submodule `N ≤ ℤ_m^d` (Definition D.1): the rows generate `N`; the first nonzero
  entry of `hᵢ` is in column `jᵢ` and `j₁ < ⋯ < j_r` (condition 1); each pivot `pᵢ = hᵢ(jᵢ)` is a
  positive divisor of `m` (condition 2); entries above a pivot satisfy `0 ≤ h_ℓ(jᵢ) < pᵢ` for
  `ℓ < i` (condition 3); and for every column `j`, `{a ∈ N : a₁ = ⋯ = a_{j−1} = 0} =
  span{hᵢ : jᵢ ≥ j}` (condition 4, (D.8)). Rows are nonzero since their pivots are.
* `HowellReduced H a`: `0 ≤ a_{jᵢ} < pᵢ` for every `i` ((D.10)).
* `howellReduce H a`: the reduction of Lemma D.1: for `i = 1, …, r`, write
  `a_{jᵢ} = qᵢpᵢ + tᵢ` and replace `a` by `a − qᵢhᵢ` ((D.11)).
* `dimIota n = d = 1 + n + n(n−1)/2`; `iotaVec k s M = (k, 2s, (4M_{ab})_{a<b}) ∈ ℤ₈^d` with the
  pairs in lexicographic order ((4.22)); `iotaD U = ι(U)` for a diagonal DCP operator
  `U = ω₈^k D(s, M)` (well defined by the uniqueness of the normal form, Proposition 2);
  `iotaDelta G = ι(Δ(G)) ≤ ℤ₈^d` (as the `ℤ₈`-span of the image, equal to the image because `ι`
  is an additive homomorphism on the group `Δ(G)`).
* `IsRREFBasis V xs`: `xs` is an ordered basis of `V ≤ 𝔽₂ⁿ` in row-reduced echelon form.
* `CanonRep n` / `IsCanonRep G R` (Definition 12): the RREF basis `x⁽¹⁾, …, x⁽ʳ⁾` of `X(G)`, the
  Howell normal form `H` of `ι(Δ(G))`, and lifts `h_j = D_j X(x⁽ʲ⁾) ∈ G` with
  `ι(D_j) = rem_H(ι(D_j))`, i.e. `ι(D_j)` Howell-reduced, where `D_j = h_j X(x⁽ʲ⁾)⁻¹ = h_j X(x⁽ʲ⁾)`.
-/

variable {n : ℕ}

/-- `H` (rows with pivot columns) is a Howell normal form of `N ≤ ℤ_m^d` (Definition D.1). -/
def IsHowellNF {m d : ℕ} (N : Submodule (ZMod m) (Fin d → ZMod m))
    (H : List ((Fin d → ZMod m) × Fin d)) : Prop :=
  Submodule.span (ZMod m) {h | ∃ p ∈ H, p.1 = h} = N ∧
  (∀ p ∈ H, p.1 p.2 ≠ 0 ∧ ∀ j, j < p.2 → p.1 j = 0) ∧
  H.Pairwise (fun p p' => p.2 < p'.2) ∧
  (∀ p ∈ H, (p.1 p.2).val ∣ m) ∧
  H.Pairwise (fun p p' => (p.1 p'.2).val < (p'.1 p'.2).val) ∧
  ∀ j : Fin d, ∀ a : Fin d → ZMod m, (a ∈ N ∧ ∀ j', j' < j → a j' = 0) ↔
    a ∈ Submodule.span (ZMod m) {h | ∃ p ∈ H, j ≤ p.2 ∧ p.1 = h}

/-- `0 ≤ a_{jᵢ} < pᵢ` for every row of `H` ((D.10)). -/
def HowellReduced {m d : ℕ} (H : List ((Fin d → ZMod m) × Fin d)) (a : Fin d → ZMod m) : Prop :=
  ∀ p ∈ H, (a p.2).val < (p.1 p.2).val

/-- Successive reduction of the pivot coordinates by the rows of `H` (Lemma D.1, (D.11)). -/
def howellReduce {m d : ℕ} (H : List ((Fin d → ZMod m) × Fin d)) (a : Fin d → ZMod m) :
    Fin d → ZMod m :=
  H.foldl (fun a p => a - (((a p.2).val / (p.1 p.2).val : ℕ) : ZMod m) • p.1) a

/-- `d = 1 + n + n(n−1)/2`. -/
def dimIota (n : ℕ) : ℕ := 1 + n + n.choose 2

/-- `ι(ω₈^k D(s, M)) = (k, 2s, (4M_{ab})_{a<b}) ∈ ℤ₈^d`, pairs in lexicographic order ((4.22)). -/
def iotaVec (k : ZMod 8) (s : Fin n → ZMod 4) (M : Matrix (Fin n) (Fin n) (ZMod 2)) :
    Fin (dimIota n) → ZMod 8 := fun j =>
  if h0 : j.val = 0 then k
  else if h : j.val ≤ n then 2 * ((s ⟨j.val - 1, by omega⟩).val : ZMod 8)
  else match (pairsLex n)[j.val - n - 1]? with
    | some p => 4 * ((M p.1 p.2).val : ZMod 8)
    | none => 0

/-- `ι(U)` for a diagonal DCP operator `U = ω₈^k D(s, M)`. -/
noncomputable def iotaD (U : Mat n) : Fin (dimIota n) → ZMod 8 :=
  Classical.epsilon fun w => ∃ (k : ZMod 8) (s : Fin n → ZMod 4)
    (M : Matrix (Fin n) (Fin n) (ZMod 2)), IsSymZD M ∧ U = nfOp k s M 0 ∧ w = iotaVec k s M

/-- `ι(Δ(G)) ≤ ℤ₈^d`. -/
noncomputable def iotaDelta (G : Subgroup (Mat n)ˣ) :
    Submodule (ZMod 8) (Fin (dimIota n) → ZMod 8) :=
  Submodule.span (ZMod 8) ((fun g : (Mat n)ˣ => iotaD (g : Mat n)) '' (DeltaG G : Set (Mat n)ˣ))

/-- `xs` is an ordered basis of `V` in row-reduced echelon form. -/
def IsRREFBasis (V : Submodule (ZMod 2) (Bits n)) (xs : List (Bits n)) : Prop :=
  LinearIndependent (ZMod 2) (fun i : Fin xs.length => xs.get i) ∧
  Submodule.span (ZMod 2) {x | x ∈ xs} = V ∧
  ∃ piv : Fin xs.length → Fin n, StrictMono piv ∧ ∀ i, xs.get i (piv i) = 1 ∧
    (∀ j, j < piv i → xs.get i j = 0) ∧ ∀ i', i' ≠ i → xs.get i' (piv i) = 0

/-- The data of a canonical representation (Definition 12). -/
structure CanonRep (n : ℕ) where
  /-- The RREF basis `x⁽¹⁾, …, x⁽ʳ⁾` of `X(G)`. -/
  basis : List (Bits n)
  /-- The Howell normal form of `ι(Δ(G))`: rows with their pivot columns. -/
  howell : List ((Fin (dimIota n) → ZMod 8) × Fin (dimIota n))
  /-- The canonical lifts `h_j`. -/
  lifts : List (Mat n)

/-- `R` is the canonical representation of `G` (Definition 12). -/
def IsCanonRep (G : Subgroup (Mat n)ˣ) (R : CanonRep n) : Prop :=
  IsRREFBasis (XG G) R.basis ∧ IsHowellNF (iotaDelta G) R.howell ∧
  List.Forall₂ (fun (h : Mat n) (x : Bits n) => (∃ g ∈ G, (g : Mat n) = h) ∧ piX h = x ∧
      HowellReduced R.howell (iotaD (h * Xs x)))
    R.lifts R.basis

end DCPSim


