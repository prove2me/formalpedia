-- Prove2me | Definitions.hex_c5.hex_d4.Def_SuperaddPerm_GroupPoly
-- name    : SuperaddPerm_GroupPoly
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:42.4008+00:00
-- url     : https://prove2.me/theorems/c5d4a4c2-493d-5270-a441-fff76b4fde6f
-- title:
--   $\ell^2(G)$, the left regular representation, reduced matrix polynomials over $F_\Theta$, $p(W)$, $\|P\|_{M_r\otimes C^*(F_s)}$, and the spectral-approximation class of Theorems 4.7/4.8
-- statement:
--   - $\ell^2(G)$ and the **left regular representation** $\lambda_G(g)\delta_h=\delta_{gh}$ (p. 13): the published `DerandSq.L2`, `DerandSq.leftReg`.
--   - A **reduced polynomial** $p=\sum_wB_w\otimes Z_w\in M_\iota\odot\mathbb C[F_\Theta]$: finitely many matrix coefficients indexed by elements of the free group $F_\Theta$ (reduced words). Its **degree** is $\max\{|w|:B_w\ne0\}$, it is **self-adjoint** when $B_{w^{-1}}=B_w^*$, and for a tuple $W=(W_\theta)$ of operators on a Hilbert space $H$, $p(W)=\sum_wB_w\otimes W(w)$ on $\mathbb C^\iota\otimes H$, where $W(w)$ substitutes $W_\theta$ for $z_\theta$ and $W_\theta^*$ for $z_\theta^{-1}$ along the reduced word (Eqs. (141)-(143), (167)).
--   - The **full group C*-norm** $\|P\|_{M_r\otimes C^*(F_s)}=\sup_W\|P(W)\|$ over all tuples of unitaries on Hilbert spaces, and **positivity on unitaries** ($P(W)\ge0$ for every unitary tuple $W$) (Eq. (172)).
--   - The Frobenius norm $\|B\|_F$, $\lambda_{\max}(T)=\max\operatorname{spec}(T)$ of a bounded self-adjoint operator, the **standard representations** $U_N=(P_{\sigma_\theta}|_{(\mathbb C^N)^\circ})_\theta$ (Eq. (144)) and the **left regular generators** $L=(\lambda(z_\theta))_\theta$ on $\ell^2(F_\Theta)$ (Eq. (146)).
--   - The **spectral-approximation property** (168) of Theorem 4.7 for the class (167) with parameters $r,D,R,\delta$: for every $1\le r'\le r$ and every self-adjoint reduced polynomial $p=\sum_{|w|\le D}B_w\otimes Z_w$ with $B_w\in M_{r'}$ and $\max_w\|B_w\|_F\le R$, $d_H(\operatorname{spec}p(U_N),\operatorname{spec}p(L))\le\delta$ (Hausdorff distance).
--
--   **Formalization Note** $\mathbb C^\iota\otimes H$ is the $\ell^2$-sum of $\iota$ copies of $H$. The supremum defining the full norm runs over Hilbert spaces in `Type` and their unitary tuples; by the universal property of $C^*(F_s)$ this is $\|P\|_{M_r\otimes C^*(F_s)}$ (every cyclic representation of the countable group $F_s$ lives on a separable space). The free group of Theorem 4.7 is $F_s$ with generators $1,\dots,s$; here it is $F_\Theta$, the tuple indexed by $\Theta$ ("indexed by $\Theta$ in a fixed order", p. 25). $(\mathbb C^N)^\circ$ and $P_\sigma|_{(\mathbb C^N)^\circ}$ are the published `StrongConv.OnesPerp`, `StrongConv.permOpPerp`.
-- source:
--   B. Lovitz and P. Wu, arXiv:2608.25961v2, Section 2.2, pp. 13-14; Eqs. (141)-(146), pp. 22; Theorem 4.7 (class (167), property (168)), p. 24; Eq. (172), p. 25

import Definitions.hex_78.hex_8b.Def_SuperaddPerm_Construction
import Definitions.hex_51.hex_bc.Def_StrongConv
import Definitions.hex_b9.hex_45.Def_DerandSq_leftReg

/-!
# Matrix-coefficient polynomials over a free group, their evaluations, and the
# spectral-approximation class of Theorems 4.7/4.8

B. Lovitz and P. Wu, arXiv:2608.25961v2, Section 2.2 (p. 13, (56)-(61)), Section 4.1
(pp. 21-22, (141)-(146)), Section 4.2 (p. 24, (166)-(169)) and Lemma 4.11 (p. 25, (172)).

* `L2G G = ℓ²(G)` (the published `DerandSq.L2`) and the left regular representation
  `λ(g) δ_h = δ_{gh}` (the published `DerandSq.leftReg`);
* a *reduced polynomial* `p = ∑_w B_w ⊗ Z_w ∈ M_ι ⊙ ℂ[F_Θ]` is a finitely supported map from the
  free group `F_Θ` (its elements are the reduced words) to matrices; its degree is the largest
  reduced length `|w|` of a word with a nonzero coefficient; it is self-adjoint when
  `B_{w⁻¹} = B_w*`;
* `p(W) = ∑_w B_w ⊗ W(w)` for a tuple `W` of unitaries on a Hilbert space `H`, acting on `ι`
  copies of `H` (the `ℓ²`-sum, standing for `ℂ^ι ⊗ H`); `W(w)` substitutes `W_θ` for `z_θ` and
  `W_θ*` for `z_θ⁻¹` along the reduced word;
* `U_N(σ) = (P_{σ_θ}|_{(ℂ^N)°})_θ` (the published `StrongConv.permOpPerp`, the permutation
  matrix `e_j ↦ e_{σ j}` restricted to `{1_N}^⊥ = (ℂ^N)°`) and `L = (λ(z_θ))_θ` on `ℓ²(F_Θ)`;
* `‖P‖_{M_r ⊗ C*(F_s)} = sup_W ‖P(W)‖` over all unitary tuples on Hilbert spaces (the universal
  property of the full group C*-algebra);
* the spectral-approximation property (168) of Theorem 4.7 for the class (167).
-/

noncomputable section

namespace SuperaddPerm

open scoped InnerProductSpace Matrix

/-- `ℓ²(G)`: the published `DerandSq.L2`. -/
abbrev L2G (G : Type*) := DerandSq.L2 G

/-- The coordinate vector `δ_g ∈ ℓ²(G)`. -/
def deltaG {G : Type*} [DecidableEq G] (g : G) : L2G G :=
  lp.single 2 g (1 : ℂ)

section Ampliation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `A ⊗ T` on `ι` copies of `H` (standing for `ℂ^ι ⊗ H`): the operator whose `(a, b)` block is
`A_{ab} T`. -/
def ampOp {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) (T : H →L[ℂ] H) :
    PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  ∑ a : ι, ∑ b : ι, A a b •
    ((PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι => H)).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.single ℂ (fun _ : ι => H) a).comp
        (T.comp (PiLp.proj 2 (fun _ : ι => H) b))))

/-- `W(w)` for a reduced word `w ∈ F_Θ` and a tuple `W` of operators: the product, in the order of
the reduced word, of `W_θ` for each letter `z_θ` and `W_θ*` for each letter `z_θ⁻¹`. -/
def wordOp {Θ : Type*} [DecidableEq Θ] (W : Θ → H →L[ℂ] H) (w : FreeGroup Θ) : H →L[ℂ] H :=
  ((FreeGroup.toWord w).map fun p => if p.2 then W p.1 else star (W p.1)).prod

end Ampliation

/-- A reduced polynomial `p = ∑_w B_w ⊗ Z_w ∈ M_ι ⊙ ℂ[F_Θ]` with `ι × ι` matrix coefficients
(p. 22, (143); p. 24, (167)). -/
abbrev GPoly (ι Θ : Type*) := FreeGroup Θ →₀ Matrix ι ι ℂ

namespace GPoly

variable {ι Θ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq Θ]

/-- `p(W) = ∑_w B_w ⊗ W(w)` on `ι` copies of `H`. -/
def eval {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (p : GPoly ι Θ) (W : Θ → H →L[ℂ] H) :
    PiLp 2 (fun _ : ι => H) →L[ℂ] PiLp 2 (fun _ : ι => H) :=
  ∑ w ∈ p.support, ampOp (p w) (wordOp W w)

/-- `p` is self-adjoint: `B_{w⁻¹} = B_w*` for every `w`. -/
def IsSelfAdjoint (p : GPoly ι Θ) : Prop :=
  ∀ w, p w⁻¹ = (p w)ᴴ

/-- The degree of `p`: the largest reduced length `|w|` of a word with `B_w ≠ 0`. -/
def degree (p : GPoly ι Θ) : ℕ :=
  p.support.sup FreeGroup.norm

/-- `‖P‖_{M_ι ⊗ C*(F_Θ)} = sup_W ‖P(W)‖`, the supremum over all tuples `W` of unitaries on Hilbert
spaces (p. 25, (172)). -/
def fullNorm (p : GPoly ι Θ) : ℝ :=
  sSup {x | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
    (_ : CompleteSpace H) (W : Θ → H →L[ℂ] H),
      (∀ θ, W θ ∈ unitary (H →L[ℂ] H)) ∧ x = ‖p.eval W‖}

/-- `P(W) ≥ 0` for every tuple `W` of unitaries on every Hilbert space (p. 25). -/
def NonnegOnUnitaries (p : GPoly ι Θ) : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : Θ → H →L[ℂ] H), (∀ θ, W θ ∈ unitary (H →L[ℂ] H)) → (p.eval W).IsPositive

end GPoly

/-- The Frobenius norm `‖B‖_F = (∑_{ij} |B_{ij}|²)^{1/2}`. -/
def frob {ι : Type*} [Fintype ι] (B : Matrix ι ι ℂ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, ‖B i j‖ ^ 2)

/-- `λ_max(T) = max spec(T)` of a bounded self-adjoint operator. -/
def maxSpec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) : ℝ :=
  sSup (spectrum ℝ T)

/-- The left regular generators `L = (λ(z_θ))_{θ ∈ Θ}` of `F_Θ` on `ℓ²(F_Θ)` (p. 22, (146)). -/
def Ltuple (Θ : Type*) : Θ → L2G (FreeGroup Θ) →L[ℂ] L2G (FreeGroup Θ) :=
  fun θ => DerandSq.leftReg (FreeGroup.of θ)

/-- The standard representations `U_N = (P_{σ_θ}|_{(ℂ^N)°})_θ` (p. 22, (144)-(145)). -/
def Utuple {Θ : Type*} {N : ℕ} (σ : Θ → Equiv.Perm (Fin N)) :
    Θ → StrongConv.OnesPerp N →L[ℂ] StrongConv.OnesPerp N :=
  fun θ => StrongConv.permOpPerp (σ θ)

/-- The spectral-approximation property (168) of Theorem 4.7 (p. 24) for the class (167) with
parameters `r, D, R, δ`: for every `1 ≤ r' ≤ r` and every self-adjoint reduced polynomial
`p = ∑_{|w| ≤ D} B_w ⊗ Z_w` with `B_w ∈ M_{r'}` and `max_w ‖B_w‖_F ≤ R`,
`d_H(spec p(U_N), spec p(L)) ≤ δ`. -/
def SpectralApprox {Θ : Type*} [DecidableEq Θ] (r D : ℕ) (Rb δ : ℝ) {N : ℕ}
    (σ : Θ → Equiv.Perm (Fin N)) : Prop :=
  ∀ r' : ℕ, 1 ≤ r' → r' ≤ r → ∀ p : GPoly (Fin r') Θ, p.IsSelfAdjoint → p.degree ≤ D →
    (∀ w, frob (p w) ≤ Rb) →
      Metric.hausdorffDist (spectrum ℝ (p.eval (Utuple σ))) (spectrum ℝ (p.eval (Ltuple Θ))) ≤ δ

end SuperaddPerm


