-- Prove2me | Definitions.hex_8b.hex_bf.Def_BoundInfo_Horodecki
-- name    : BoundInfo_Horodecki
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:32.543879+00:00
-- url     : https://prove2.me/theorems/8bbf07fa-f4e8-5882-9f99-e348d2770f30
-- title:
--   The standard-basis Horodecki family (Table II), its degradation, the GGK inequality and the coset and parity-coset filters
-- statement:
--   $X,Y\in\mathbb F_3$ (`ZMod 3`), $2\le\alpha\le5$, $\beta=5-\alpha$, $w(0)=2$, $w(1)=\alpha$, $w(2)=\beta$. **Table II source** (I.1)-(I.2): Eve sees $\perp$ when $x=y$ (slice $\frac2{21}I_3$) and the ordered pair $(x,y)$ otherwise (slice $\frac{w(y-x)}{21}E_{xy}$), so $P_{XY}(x,y)=w(y-x)/21$.
--
--   - The degradation of Sec. I.2 ($2\le\alpha\le3$): $\perp\mapsto\star$; the symbol $(x,y)$ goes to $\star$ with probability $2/w(y-x)$ and is kept otherwise.
--   - **GGK inequality** (I.10) on $n$ copies: $\sum_{z^n}\sqrt{P(z^n,A_1,B_1)P(z^n,A_2,B_2)}>\sqrt{P(A_1,B_2)P(A_2,B_1)}$ with $P(z^n,A,B)=P(Z^n=z^n,X^n\in A,Y^n\in B)$.
--   - **Coset filters** (Sec. I.5): cosets $L+e$ of a subspace $L\le\mathbb F_3^n$; $W(d)=\prod_iw(d_i)$ (I.22); $G(C)=\{d\in C:\exists h\in C,\ d_ih_i=0\ \forall i\}$ (I.24). The two-copy sets $L=\{00,12,21\}$, $e=(0,1)$, $L+ce$ (I.11)-(I.12) and $q(\alpha)=\alpha^4-9\alpha^3+46\alpha^2-92\alpha-40$ (I.19).
--   - **Parity-coset filters** (Sec. I.6): $C_j=\{u\in\mathbb F_3^m:\sum u_i=j\}$, $L_m=C_0$ (I.29); $E_r$ repeats each coordinate $r$ times (I.30); $S_j^{(m)}=\sum_{u\in C_j}A_r^{N_0(u)}B_r^{N_1(u)}C_r^{N_2(u)}$ and $T_j^{(m)}$ the same sum over $u\in\{1,2\}^m$ without $A_r$, with $A_r=2^r$, $B_r=\alpha^r$, $C_r=\beta^r$ (I.32)-(I.33); the criterion $(S_c^{(m)}-T_c^{(m)})^2>S_{-c}^{(m)}S_0^{(m)}$ (I.34).
--
--   **Formalization Note** Table II prints rows $y$ and columns $x$: the entry in column $x=1$, row $y=0$ is $(10)\,5-\alpha$, as in (I.1) ($y-x=-1\mapsto\beta$). The degradation also sends the zero-probability symbols $(x,x)$ to $\star$. $E_r(u)$ has coordinate $k$ equal to $u_{\lfloor k/r\rfloor}$. The GGK predicate is the strict inequality only; the disjointness and nonemptiness of the sets hold for every filter used here.
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Table II, p. 4; Eqs. (I.1)-(I.3), p. 15; (I.10)-(I.12), (I.19), pp. 16-17; (I.22)-(I.24), p. 17; (I.29)-(I.34), p. 18

import Mathlib
import Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory

set_option autoImplicit false

open Classical

noncomputable section

/-!
The standard-basis Horodecki family of Table II and Appendix I (Pauwels, Gisin, Renner,
arXiv:2607.25838v2, Table II, p. 4; Eqs. (I.1)-(I.3), p. 15; the GGK inequality (I.10), p. 16;
the coset filters (I.11)-(I.12), (I.19), (I.22)-(I.24), pp. 16-17; the parity-coset filters
(I.29)-(I.34), p. 18).

`X, Y ∈ F₃` are `ZMod 3`. Eve's symbol is `⊥` (`none`) on the diagonal and the ordered pair
`(x, y)` (`some (x, y)`) off the diagonal. With `β = 5 − α`,
`P(x, y) = w(y − x)/21`, `w(0) = 2`, `w(1) = α`, `w(2) = β` (I.2). Table II prints rows `y` and
columns `x`; the entry in column `x = 1`, row `y = 0` is `(10) 5 − α`, as in (I.1).
-/

namespace BoundInfo

/-- The unnormalized weight `w(d)` of a difference `d = y − x ∈ F₃` (I.2):
`w(0) = 2`, `w(1) = α`, `w(2) = β = 5 − α`. -/
def horWeight (α : ℝ) (d : ZMod 3) : ℝ :=
  if d = 0 then 2 else if d = 1 then α else 5 - α

/-- The Table II source (I.1): `M_⊥ = (2/21) I₃`, and the off-diagonal symbol `(x, y)` has slice
`(w(y − x)/21) E_{xy}`. -/
def horSource (α : ℝ) : ZMod 3 × ZMod 3 × Option (ZMod 3 × ZMod 3) → ℝ :=
  fun p => match p.2.2 with
    | none => if p.1 = p.2.1 then 2 / 21 else 0
    | some c => if c = (p.1, p.2.1) ∧ p.1 ≠ p.2.1 then horWeight α (p.2.1 - p.1) / 21 else 0

/-- The degradation of Sec. I.2 (p. 15), for `2 ≤ α ≤ 3`: the diagonal symbol `⊥` goes entirely to
the new output `⋆` (`none`); the off-diagonal symbol `(x, y)` goes to `⋆` with probability
`2/w(y − x)` and is kept (`some (x, y)`) otherwise. -/
def starDegradation (α : ℝ) : Option (ZMod 3 × ZMod 3) → Option (ZMod 3 × ZMod 3) → ℝ :=
  fun z o => match z, o with
    | none, none => 1
    | none, some _ => 0
    | some c, none => 2 / horWeight α (c.2 - c.1)
    | some c, some c' => if c' = c then 1 - 2 / horWeight α (c.2 - c.1) else 0

/-! ### The GGK inequality (I.10) -/

/-- `P(zⁿ, A, B) = P(Zⁿ = zⁿ, Xⁿ ∈ A, Yⁿ ∈ B)` for `n` i.i.d. copies of the source `P`. -/
def ggkMass {X Y Z : Type*} (P : X × Y × Z → ℝ) (n : ℕ) (A : Finset (Fin n → X))
    (B : Finset (Fin n → Y)) (zs : Fin n → Z) : ℝ :=
  ∑ xs ∈ A, ∑ ys ∈ B, ∏ i, P (xs i, ys i, zs i)

/-- `P(A, B) = P(Xⁿ ∈ A, Yⁿ ∈ B)`. -/
def ggkProb {X Y Z : Type*} [Fintype Z] (P : X × Y × Z → ℝ) (n : ℕ) (A : Finset (Fin n → X))
    (B : Finset (Fin n → Y)) : ℝ :=
  ∑ zs : Fin n → Z, ggkMass P n A B zs

/-- The strict GGK inequality (I.10) for blocklength `n` and sets `A₁, A₂ ⊆ Xⁿ`, `B₁, B₂ ⊆ Yⁿ`:
`∑_{zⁿ} √(P(zⁿ, A₁, B₁) P(zⁿ, A₂, B₂)) > √(P(A₁, B₂) P(A₂, B₁))`. -/
def GGKInequality {X Y Z : Type*} [Fintype Z] (P : X × Y × Z → ℝ) (n : ℕ)
    (A₁ A₂ : Finset (Fin n → X)) (B₁ B₂ : Finset (Fin n → Y)) : Prop :=
  Real.sqrt (ggkProb P n A₁ B₂ * ggkProb P n A₂ B₁) <
    ∑ zs : Fin n → Z, Real.sqrt (ggkMass P n A₁ B₁ zs * ggkMass P n A₂ B₂ zs)

/-! ### Coset filters (Sec. I.5) -/

/-- The coset `L + e = {x : x − e ∈ L}` of a subspace `L ≤ F₃ⁿ`, as a finite set. -/
def coset {n : ℕ} (L : Submodule (ZMod 3) (Fin n → ZMod 3)) (e : Fin n → ZMod 3) :
    Finset (Fin n → ZMod 3) :=
  Finset.univ.filter (fun x => x - e ∈ L)

/-- The unnormalized weight `W(d) = ∏ᵢ w(dᵢ)` of a difference word (I.22). -/
def wordWeight {n : ℕ} (α : ℝ) (d : Fin n → ZMod 3) : ℝ :=
  ∏ i, horWeight α (d i)

/-- `G(C) = {d ∈ C : ∃ h ∈ C, dᵢ hᵢ = 0 for every i}` (I.24). -/
def goodSet {n : ℕ} (C : Finset (Fin n → ZMod 3)) : Finset (Fin n → ZMod 3) :=
  C.filter (fun d => ∃ h ∈ C, ∀ i, d i * h i = 0)

/-! ### The two-copy filter (Sec. I.4) -/

/-- `L = {00, 12, 21} ⊆ F₃²` (I.11). -/
def twoCopyL : Finset (Fin 2 → ZMod 3) := {![0, 0], ![1, 2], ![2, 1]}

/-- `e = (0, 1)` (I.11). -/
def twoCopyE : Fin 2 → ZMod 3 := ![0, 1]

/-- The translate `L + c e` of `L`. -/
def twoCopyShift (c : ZMod 3) : Finset (Fin 2 → ZMod 3) :=
  twoCopyL.image (fun x => x + c • twoCopyE)

/-- `q(α) = α⁴ − 9α³ + 46α² − 92α − 40` (I.19). -/
def ggkQuartic (α : ℝ) : ℝ := α ^ 4 - 9 * α ^ 3 + 46 * α ^ 2 - 92 * α - 40

/-! ### Parity-coset filters (Sec. I.6) -/

/-- The residue `∑ᵢ uᵢ mod 3` of a word. -/
def residue {m : ℕ} (u : Fin m → ZMod 3) : ZMod 3 := ∑ i, u i

/-- `C_j = {u ∈ F₃ᵐ : ∑ uᵢ = j}` (I.29); `L_m = C₀`. -/
def residueClass (m : ℕ) (j : ZMod 3) : Finset (Fin m → ZMod 3) :=
  Finset.univ.filter (fun u => residue u = j)

/-- `E_r(u₁, …, u_m) = (u₁, …, u₁, …, u_m, …, u_m)` (each coordinate repeated `r` times)
(I.30); coordinate `k` of the image is `u_{⌊k / r⌋}`. -/
def repeatWord {m : ℕ} (r : ℕ) (u : Fin m → ZMod 3) : Fin (m * r) → ZMod 3 :=
  fun k => u ⟨k / r, Nat.div_lt_of_lt_mul (Nat.mul_comm m r ▸ k.isLt)⟩

/-- The image `E_r(S)` of a set of words. -/
def repeatSet {m : ℕ} (r : ℕ) (S : Finset (Fin m → ZMod 3)) : Finset (Fin (m * r) → ZMod 3) :=
  S.image (repeatWord r)

/-- `N_k(u)`, the number of coordinates of `u` equal to `k`. -/
def symCount {m : ℕ} (u : Fin m → ZMod 3) (k : ZMod 3) : ℕ :=
  (Finset.univ.filter (fun i => u i = k)).card

/-- The weighted residue sum `S_j^{(m)} = ∑_{u ∈ F₃ᵐ, ∑u = j} A_r^{N₀(u)} B_r^{N₁(u)} C_r^{N₂(u)}`
with `A_r = 2^r`, `B_r = α^r`, `C_r = β^r`, `β = 5 − α` (I.32). -/
def residueSumS (α : ℝ) (m r : ℕ) (j : ZMod 3) : ℝ :=
  ∑ u ∈ residueClass m j,
    ((2 : ℝ) ^ r) ^ symCount u 0 * (α ^ r) ^ symCount u 1 * ((5 - α) ^ r) ^ symCount u 2

/-- `T_j^{(m)} = ∑_{u ∈ {1,2}ᵐ, ∑u = j} B_r^{N₁(u)} C_r^{N₂(u)}` (I.33). -/
def residueSumT (α : ℝ) (m r : ℕ) (j : ZMod 3) : ℝ :=
  ∑ u ∈ (residueClass m j).filter (fun u => ∀ i, u i ≠ 0),
    (α ^ r) ^ symCount u 1 * ((5 - α) ^ r) ^ symCount u 2

/-- The parity-coset criterion (I.34): `(S_c^{(m)} − T_c^{(m)})² > S_{−c}^{(m)} S_0^{(m)}`. -/
def ParityCriterion (α : ℝ) (m r : ℕ) (c : ZMod 3) : Prop :=
  residueSumS α m r (-c) * residueSumS α m r 0 < (residueSumS α m r c - residueSumT α m r c) ^ 2

end BoundInfo


