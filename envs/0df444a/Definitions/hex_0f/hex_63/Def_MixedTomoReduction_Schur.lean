-- Prove2me | Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur
-- name    : MixedTomoReduction_Schur
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:41:28.769209+00:00
-- url     : https://prove2.me/theorems/0f63e722-859c-50e7-ac03-465ec8081c81
-- title:
--   Schur–Weyl duality, the random purification channel, quasi-purification and the Hilbert–Schmidt PGM
-- statement:
--   This module formalizes the representation-theoretic objects of Sections 2.3, 3 and 6.2 and Appendix A.
--
--   1. **Tableaux.** Standard Young tableaux of shape $\lambda$ (entries $1,\dots,n$, strictly increasing along rows and down columns) index Young's orthogonal basis of the Specht module $\mathrm{Sp}_\lambda$, $\dim(\lambda)$ is their number; semistandard tableaux with alphabet $[t]$ index a basis of the Weyl module $V^t_\lambda$, $\dim(V^t_\lambda)$ is their number. Young diagrams, $\ell(\lambda)$ and the diagrams $\lambda\vdash n$ with $\ell(\lambda)\le d$ are the published `MixedCloning.Optimal` definitions.
--   2. **Young's orthogonal form**: with $\varrho=c_T(i+1)-c_T(i)$ (contents),
--   $$\kappa_\lambda(s_i)|T\rangle=\varrho^{-1}|T\rangle+\sqrt{1-\varrho^{-2}}\,|s_iT\rangle .$$
--   3. **A Schur transform** (pp. 18–19): a unitary $U^d_{\mathrm{Schur}}$ onto $\bigoplus_{\lambda\vdash n,\ell(\lambda)\le d}\mathrm{Sp}_\lambda\otimes V^d_\lambda$ (basis $|\lambda\rangle_Y|S\rangle_P|T\rangle_Q$) with
--   $$U^d_{\mathrm{Schur}}\,P(\pi)Q_d(M)\,(U^d_{\mathrm{Schur}})^\dagger=\sum_{\lambda}|\lambda\rangle\langle\lambda|\otimes\kappa_\lambda(\pi)\otimes\nu^d_\lambda(M)$$
--   for every $\pi\in S_n$ and every matrix $M$, where $\kappa_\lambda$ is Young's orthogonal representation; $s^d_\lambda(\rho)=\operatorname{tr}\nu^d_\lambda(\rho)$. Two transforms act on $A_1\dots A_n$ and $B_1\dots B_n$ as $U^d_{\mathrm{Schur}}\otimes U^r_{\mathrm{Schur}}$.
--   4. **The Specht EPR state** $|\mathrm{EPR}_\lambda\rangle=\dim(\lambda)^{-1/2}\sum_S|S\rangle|S\rangle$ (Definition 3.1) and the operators on the right of Lemmas 3.2, 3.4 and A.4.
--   5. **Weak Schur sampling**: outcome $\lambda$ with probability $\operatorname{tr}(\Pi_\lambda U\psi U^\dagger)$ and post-measurement state $\rho|_\lambda=|\lambda\rangle\langle\lambda|\otimes\frac{I_{\dim(\lambda)}}{\dim(\lambda)}\otimes\frac{\nu^d_\lambda(\rho)}{s^d_\lambda(\rho)}$ (Figure 8, step 2).
--   6. **The random purification channel** $\Phi^{d,r}_{\mathrm{Purify}}$ in Kraus form (Eq. (33)): $K_{\lambda ST}=|\lambda\lambda\rangle\langle\lambda|\otimes|\mathrm{EPR}_\lambda\rangle\langle S|\otimes|T\rangle_{Q'}/\sqrt{\dim V^r_\lambda}\otimes I_Q$, its adjoint, and the map on $(\mathbb C^d)^{\otimes n}$ obtained by conjugating with the Schur transforms (Figure 8).
--   7. **Quasi-purification** (Figure 11): $\tau_\lambda(\rho)=(U^d_{\mathrm{Schur}}\otimes U^\ell_{\mathrm{Schur}})^\dagger\Phi^{d,\ell}_{\mathrm{Purify}}(\rho|_\lambda)(U^d_{\mathrm{Schur}}\otimes U^\ell_{\mathrm{Schur}})$, $\ell=\ell(\lambda)$, the expectations of $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$ and $\mathbf E[\ell(\boldsymbol\lambda)]$.
--   8. **The rank-$r$ Hilbert–Schmidt measure** $\mu^{d,r}_{\mathrm{HS}}$ (Definition A.1), the law of $\operatorname{tr}_B|u\rangle\langle u|$ for Haar-random unit $|u\rangle\in\mathbb C^d\otimes\mathbb C^r$, and its **pretty good measurement** $M^{d,r}_{\mathrm{HS}}(\sigma)=N^{-1/2}\sigma^{\otimes n}N^{-1/2}\,d\mu^{d,r}_{\mathrm{HS}}(\sigma)$, $N=\int\sigma^{\otimes n}d\mu^{d,r}_{\mathrm{HS}}$, $N^{-1/2}$ the Moore–Penrose pseudoinverse square root (Eq. (28)); the probabilities $\Pr_{\mathrm{PGM}}[\sigma\in X\mid\psi]$ and $\Pr_{\mathrm{Mix}(\mathcal A_{\mathrm{GPS}})}[\sigma\in X\mid\psi]$ (p. 44).
--
--   **Formalization Note** The paper's Schur transform is one fixed unitary; here a `SchurTransform` is any unitary satisfying the displayed identity with Young's orthogonal representation, with any orthonormal basis of each $V^d_\lambda$ (the Gelfand–Tsetlin basis is one). Tableaux of differently typed shapes are compared through their cell-to-entry maps. $\rho|_\lambda$ is $0$ when $s^d_\lambda(\rho)=0$ (an outcome of probability $0$). Tableau entries are $0,\dots,n-1$.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, pp. 17–19 (Section 2.3), p. 19 (Definition 3.1), pp. 22–23 (Figure 8, Notation 3.5), p. 38 (Figure 11), pp. 43–45 (Definitions A.1, A.2, Eqs. (28)–(33))

import Mathlib
import Definitions.hex_20.hex_db.Def_MixedTomoReduction_Circuits

/-!
# Schur–Weyl duality, the random purification channel, quasi-purification and the
# Hilbert–Schmidt pretty good measurement

Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1: Section 2.3 (pp. 17–19), Definition 3.1
(p. 19), Figure 8 and Notation 3.5 (pp. 22–23), Figure 11 (p. 38), Appendix A (pp. 43–46).

Young diagrams, `ℓ(λ)` (`height`), the diagrams `λ ⊢ n` with `ℓ(λ) ≤ d` (`partitions n d`),
semistandard tableaux (`IsSSYT`) and contents are the published definitions of
`Definitions.Def_MixedCloning_Optimal_Schur`.

**Schur transforms.** The paper fixes one Schur transform `U^d_Schur` (computed by [BCH05]), whose
symmetric-group factor is Young's orthogonal representation `κ_λ` in Young's orthogonal basis
`{|S⟩ : S an SYT of shape λ}` and whose unitary-group factor `ν^d_λ` is written in the
Gelfand–Tsetlin basis `{|T⟩ : T an SSYT of shape λ, alphabet [d]}` (pp. 18–19). Here a
`SchurTransform d n` is any unitary `U` from `(ℂᵈ)^{⊗n}` onto `⊕_{λ ⊢ n, ℓ(λ) ≤ d} Sp_λ ⊗ V^d_λ`
(basis `|λ⟩|S⟩|T⟩`) with
`U P(π) Q_d(M) U† = Σ_λ |λ⟩⟨λ| ⊗ κ_λ(π) ⊗ ν^d_λ(M)` for every permutation `π` and every matrix `M`,
where `κ_λ` is Young's orthogonal representation; the basis of each `V^d_λ` (indexed by the SSYTs)
is any orthonormal basis, the Gelfand–Tsetlin basis being one choice. `ν^d_λ(ρ)` for a singular `ρ`
is the polynomial extension (p. 18), which is what the identity for all `M` gives.
-/

noncomputable section

namespace MixedTomoReduction

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder Classical

/-! ### Tableaux -/

/-- `T` is a standard Young tableau of shape `L` with entries `0, …, n−1` (the paper's `1, …, n`):
a bijection from the cells, strictly increasing along rows and down columns (p. 17). -/
def IsSYT {n : ℕ} (L : YoungDiagram) (T : Cell L → Fin n) : Prop :=
  Function.Bijective T ∧
  (∀ x y : Cell L, x.val.1 = y.val.1 → x.val.2 < y.val.2 → T x < T y) ∧
  (∀ x y : Cell L, x.val.2 = y.val.2 → x.val.1 < y.val.1 → T x < T y)

/-- Standard Young tableaux of shape `L` with entries in `Fin n`: Young's orthogonal basis of the
Specht module `Sp_λ` (p. 18). -/
def SYT (n : ℕ) (L : YoungDiagram) : Type := {T : Cell L → Fin n // IsSYT L T}

/-- Semistandard Young tableaux of shape `L` and alphabet `Fin t`: the index set of the
orthonormal basis of the Weyl module `V^t_λ` (p. 18). -/
def SSYT (L : YoungDiagram) (t : ℕ) : Type := {T : Cell L → Fin t // IsSSYT L t T}

instance (n : ℕ) (L : YoungDiagram) : Fintype (SYT n L) := by
  unfold SYT; exact Fintype.ofFinite _
instance (n : ℕ) (L : YoungDiagram) : DecidableEq (SYT n L) := Classical.decEq _
instance (L : YoungDiagram) (t : ℕ) : Fintype (SSYT L t) := by
  unfold SSYT; exact Fintype.ofFinite _
instance (L : YoungDiagram) (t : ℕ) : DecidableEq (SSYT L t) := Classical.decEq _

/-- `dim(λ)`, the number of SYTs of shape `λ` (`= spechtDim λ` for `λ ⊢ n`). -/
def specht (n : ℕ) (L : YoungDiagram) : ℕ := Fintype.card (SYT n L)

/-- `dim(V^t_λ)`, the number of SSYTs of shape `λ` and alphabet `[t]` (`= schurCount λ t`). -/
def weylDim (L : YoungDiagram) (t : ℕ) : ℕ := Fintype.card (SSYT L t)

/-- A tableau as a partial function on `ℕ × ℕ` (cells outside the shape map to `none`); two
tableaux (of possibly differently typed shapes) are equal as tableaux iff their codes agree. -/
def SYT.code {n : ℕ} {L : YoungDiagram} (S : SYT n L) : ℕ × ℕ → Option (Fin n) :=
  fun c => if h : c ∈ L.cells then some (S.val ⟨c, h⟩) else none

/-- The code of a semistandard tableau, as for `SYT.code`. -/
def SSYT.code {L : YoungDiagram} {t : ℕ} (T : SSYT L t) : ℕ × ℕ → Option (Fin t) :=
  fun c => if h : c ∈ L.cells then some (T.val ⟨c, h⟩) else none

/-- The cell of `S` containing the entry `k`. -/
def SYT.cellOf {n : ℕ} {L : YoungDiagram} (S : SYT n L) (k : Fin n) : Cell L :=
  (Equiv.ofBijective S.val S.property.1).symm k

/-- The axial distance `c(j) − c(i)` between the cells containing `j` and `i`, `c` the content
`column − row`. -/
def SYT.axial {n : ℕ} {L : YoungDiagram} (S : SYT n L) (i j : Fin n) : ℤ :=
  content (S.cellOf j).val - content (S.cellOf i).val

/-- Young's orthogonal form of the adjacent transposition `s_i = (i, i+1)` (`0`-based `i`,
`i + 1 < n`) on the basis `{|T⟩}` of SYTs: with `ϱ = c_T(i+1) − c_T(i)`,
`κ(s_i)|T⟩ = ϱ⁻¹ |T⟩ + √(1 − ϱ⁻²) |s_i T⟩`, where `s_i T` exchanges the entries `i, i+1` (the second
term is absent when `s_i T` is not standard, i.e. `ϱ = ±1`). The entry `(S, T)` is the coefficient
of `|S⟩` in `κ(s_i)|T⟩`. -/
def youngMatrix {n : ℕ} (L : YoungDiagram) (i : ℕ) (h : i + 1 < n) :
    Matrix (SYT n L) (SYT n L) ℂ :=
  fun S T =>
    let ϱ : ℝ := (T.axial ⟨i, by omega⟩ ⟨i + 1, h⟩ : ℝ)
    if S = T then ((ϱ⁻¹ : ℝ) : ℂ)
    else if S.val = (Equiv.swap (⟨i, by omega⟩ : Fin n) ⟨i + 1, h⟩) ∘ T.val then
      ((Real.sqrt (1 - ϱ⁻¹ ^ 2) : ℝ) : ℂ)
    else 0

/-! ### The Schur basis -/

/-- The Young diagrams `λ ⊢ n` with `ℓ(λ) ≤ d`. -/
abbrev PartIdx (n d : ℕ) := {L : YoungDiagram // L ∈ partitions n d}

instance (n d : ℕ) : DecidableEq (PartIdx n d) := Classical.decEq _

/-- The Schur basis `|λ⟩_Y |S⟩_P |T⟩_Q` of `(ℂᵈ)^{⊗n}` (p. 19): `λ ⊢ n` with `ℓ(λ) ≤ d`, `S` an
SYT of shape `λ`, `T` an SSYT of shape `λ` and alphabet `[d]`. -/
abbrev SchurIdx (d n : ℕ) := Σ L : PartIdx n d, SYT n L.val × SSYT L.val d

instance (d n : ℕ) : DecidableEq (SchurIdx d n) := Classical.decEq _

/-- Transport of a tableau along an equality of shapes. -/
def castSYT {n : ℕ} {L L' : YoungDiagram} (h : L = L') (S : SYT n L) : SYT n L' := h ▸ S

/-- Transport of a semistandard tableau along an equality of shapes. -/
def castSSYT {t : ℕ} {L L' : YoungDiagram} (h : L = L') (T : SSYT L t) : SSYT L' t := h ▸ T

/-- The block operator `Σ_λ |λ⟩⟨λ| ⊗ κ_λ ⊗ ν_λ` on the Schur basis. -/
def schurBlock {d n : ℕ} (κ : ∀ L : PartIdx n d, Matrix (SYT n L.val) (SYT n L.val) ℂ)
    (ν : ∀ L : PartIdx n d, Op (SSYT L.val d)) : Op (SchurIdx d n) :=
  fun x y => if h : y.1 = x.1 then
    κ x.1 x.2.1 (castSYT (congrArg Subtype.val h) y.2.1) *
      ν x.1 x.2.2 (castSSYT (congrArg Subtype.val h) y.2.2)
  else 0

/-- A Schur transform `U^d_Schur` of `(ℂᵈ)^{⊗n}` with Young's orthogonal representation on the
symmetric-group register (pp. 18–19): a unitary `U` with
`U · P(π) Q_d(M) · U† = Σ_{λ ⊢ n, ℓ(λ) ≤ d} |λ⟩⟨λ| ⊗ κ_λ(π) ⊗ ν^d_λ(M)` for all `π ∈ Sₙ` and all
`M ∈ ℂ^{d×d}` (`Q_d(M) = M^{⊗n}`), where `κ_λ` is a representation of `Sₙ` whose value on every
adjacent transposition is Young's orthogonal form. -/
structure SchurTransform (d n : ℕ) where
  /-- The unitary change of basis. -/
  U : Matrix (SchurIdx d n) (Word (Fin d) n) ℂ
  /-- Young's orthogonal representation `κ_λ`. -/
  κ : ∀ L : PartIdx n d, Equiv.Perm (Fin n) →* Matrix (SYT n L.val) (SYT n L.val) ℂ
  /-- The polynomial representation `ν^d_λ`, extended to all matrices. -/
  ν : ∀ L : PartIdx n d, Op (Fin d) → Op (SSYT L.val d)
  /-- `U†U = I`. -/
  isometry : U.conjTranspose * U = 1
  /-- `UU† = I`. -/
  coisometry : U * U.conjTranspose = 1
  /-- `κ_λ(s_i)` is Young's orthogonal form. -/
  young : ∀ (L : PartIdx n d) (i : ℕ) (h : i + 1 < n),
    κ L (Equiv.swap ⟨i, by omega⟩ ⟨i + 1, h⟩) = youngMatrix L.val i h
  /-- Schur–Weyl duality. -/
  duality : ∀ (π : Equiv.Perm (Fin n)) (M : Op (Fin d)),
    U * (permMatrix n π * tensorPower n M) * U.conjTranspose = schurBlock (fun L => κ L π) (fun L => ν L M)

/-- `s^d_λ(ρ) = tr ν^d_λ(ρ)` (the Schur polynomial of the spectrum of `ρ`; used on pp. 22–23). -/
def schurS {d n : ℕ} (T : SchurTransform d n) (L : PartIdx n d) (ρ : Op (Fin d)) : ℂ :=
  (T.ν L ρ).trace

/-- `U^d_Schur ⊗ U^r_Schur` on the registers `A₁B₁ … AₙBₙ` (p. 19): the first transform acts on the
`A` registers, the second on the `B` registers. The output index is `(Y P Q, Y′ P′ Q′)`. -/
def doubleU {d r n : ℕ} (T₁ : SchurTransform d n) (T₂ : SchurTransform r n) :
    Matrix (SchurIdx d n × SchurIdx r n) (Word (Fin d × Fin r) n) ℂ :=
  fun x w => T₁.U x.1 (fun t => (w t).1) * T₂.U x.2 (fun t => (w t).2)

/-- The amplitude of `|λλ⟩_{YY′} |EPR_λ⟩_{PP′}` (Definition 3.1, p. 19,
`|EPR_λ⟩ = dim(λ)^{−1/2} Σ_S |S⟩|S⟩`) at the pair of Schur basis labels `(λ,S,·)`, `(λ′,S′,·)`:
`dim(λ)^{−1/2}` if `λ = λ′` and `S = S′`, else `0`. -/
def eprCoef {d r n : ℕ} (x : SchurIdx d n) (x' : SchurIdx r n) : ℂ :=
  if x.1.val = x'.1.val ∧ x.2.1.code = x'.2.1.code then
    (((Real.sqrt (specht n x.1.val))⁻¹ : ℝ) : ℂ)
  else 0

/-- The operator `Σ_{λ ⊢ n, ℓ(λ) ≤ r} |λλ⟩⟨λλ|_{YY′} ⊗ |EPR_λ⟩⟨EPR_λ|_{PP′} ⊗ I_{QQ′}`
(right side of Lemma 3.2, Eq. (11)); `λ` ranges over the diagrams labelling both Schur bases. -/
def symProjSchur (d r n : ℕ) : Op (SchurIdx d n × SchurIdx r n) :=
  fun X Y =>
    if X.1.1.val = Y.1.1.val ∧ X.1.2.2.code = Y.1.2.2.code ∧ X.2.2.2.code = Y.2.2.2.code then
      eprCoef X.1 X.2 * conj (eprCoef Y.1 Y.2)
    else 0

/-- The `(Q, Q)` block of `f_λ` between two Schur basis labels with the same `λ`. -/
def blockQ {d n : ℕ} (f : ∀ L : PartIdx n d, Op (SSYT L.val d)) (x y : SchurIdx d n) : ℂ :=
  if h : y.1 = x.1 then f x.1 x.2.2 (castSSYT (congrArg Subtype.val h) y.2.2) else 0

/-- `Σ_{λ ⊢ n, ℓ(λ) ≤ r} dim(λ) |λλ⟩⟨λλ|_{YY′} ⊗ |EPR_λ⟩⟨EPR_λ|_{PP′} ⊗ ν^d_λ(ρ)_Q ⊗
(I_{dim(V^r_λ)}/dim(V^r_λ))_{Q′}` (right side of Lemma 3.4, p. 21). -/
def randPurSchur {d n : ℕ} (T₁ : SchurTransform d n) (r : ℕ) (ρ : Op (Fin d)) :
    Op (SchurIdx d n × SchurIdx r n) :=
  fun X Y =>
    if X.1.1.val = Y.1.1.val ∧ X.2.2.2.code = Y.2.2.2.code then
      (specht n X.1.1.val : ℂ) * eprCoef X.1 X.2 * conj (eprCoef Y.1 Y.2) *
        blockQ (fun L => T₁.ν L ρ) X.1 Y.1 * ((weylDim X.1.1.val r : ℂ))⁻¹
    else 0

/-- `Σ_{λ ⊢ n, ℓ(λ) ≤ r} (dim(λ)/dim(V^r_λ)) |λ⟩⟨λ| ⊗ I_{dim(λ)} ⊗ ν^d_λ(σ)` on the Schur basis of
`(ℂᵈ)^{⊗n}` (right side of Lemma A.4, p. 45). -/
def adjPureSchur {d n : ℕ} (T₁ : SchurTransform d n) (r : ℕ) (σ : Op (Fin d)) :
    Op (SchurIdx d n) :=
  fun x y =>
    if height x.1.val ≤ r ∧ x.2.1.code = y.2.1.code then
      ((specht n x.1.val : ℂ) / (weylDim x.1.val r : ℂ)) * blockQ (fun L => T₁.ν L σ) x y
    else 0

/-! ### Weak Schur sampling (pp. 19, 22–23) -/

/-- `Π_λ = |λ⟩⟨λ| ⊗ I_{dim(λ)} ⊗ I_{dim(V^d_λ)}` in the Schur basis. -/
def wssProj {d n : ℕ} (L : PartIdx n d) : Op (SchurIdx d n) :=
  Matrix.diagonal fun x => if x.1 = L then 1 else 0

/-- The probability `tr(Π_λ U ψ U†)` of the outcome `λ` of weak Schur sampling on `ψ`. -/
def wssProb {d n : ℕ} (T : SchurTransform d n) (ψ : Op (Word (Fin d) n)) (L : PartIdx n d) : ℝ :=
  (wssProj L * (T.U * ψ * T.U.conjTranspose)).trace.re

/-- The post-measurement state
`ρ|λ = |λ⟩⟨λ|_Y ⊗ (I_{dim(λ)}/dim(λ))_P ⊗ (ν^d_λ(ρ)/s^d_λ(ρ))_Q` in the Schur basis (Figure 8,
step 2, p. 22); it is `0` when `s^d_λ(ρ) = 0` (an outcome of probability `0`). -/
def postWSS {d n : ℕ} (T : SchurTransform d n) (ρ : Op (Fin d)) (L : PartIdx n d) :
    Op (SchurIdx d n) :=
  fun x y =>
    if x.1 = L ∧ y.1 = L then
      (if x.2.1.code = y.2.1.code then ((specht n L.val : ℂ))⁻¹ else 0) *
        (schurS T L ρ)⁻¹ * blockQ (fun L' => T.ν L' ρ) x y
    else 0

/-- `E_λ[f(λ)] = Σ_λ Pr[λ] f(λ)` over the outcome `λ` of weak Schur sampling on `ρ^{⊗n}`. -/
def wssMean {d n : ℕ} {E : Type} [AddCommMonoid E] [Module ℝ E] (T : SchurTransform d n)
    (ρ : Op (Fin d)) (f : PartIdx n d → E) : E :=
  ∑ L, wssProb T (tensorPower n ρ) L • f L

/-! ### The random purification channel in Kraus form (Eq. (33), p. 45; Figure 8) -/

/-- Labels `(λ, S, T)` of the Kraus operators: `λ ⊢ n`, `ℓ(λ) ≤ d`, `S` an SYT of shape `λ`, `T` an
SSYT of shape `λ` and alphabet `[r]` (none exist when `ℓ(λ) > r`). -/
abbrev KrausIdx (d r n : ℕ) := Σ L : PartIdx n d, SYT n L.val × SSYT L.val r

/-- `K_{λST} = |λλ⟩_{YY′}⟨λ|_Y ⊗ |EPR_λ⟩_{PP′}⟨S|_P ⊗ |T⟩_{Q′}/√dim(V^r_λ) ⊗ I_Q` (Eq. (33)). -/
def krausOp {d r n : ℕ} (k : KrausIdx d r n) :
    Matrix (SchurIdx d n × SchurIdx r n) (SchurIdx d n) ℂ :=
  fun X y =>
    if y.1 = k.1 ∧ X.1.1 = k.1 ∧ y.2.1.code = k.2.1.code ∧ X.2.2.2.code = k.2.2.code ∧
        X.1.2.2.code = y.2.2.code then
      eprCoef X.1 X.2 * (((Real.sqrt (weylDim k.1.val r))⁻¹ : ℝ) : ℂ)
    else 0

/-- `Φ^{d,r}_Purify` on states written in the Schur basis: `ψ ↦ Σ_{λ,S,T} K_{λST} ψ K_{λST}†`
(Figure 8, steps 2–5; Notation 3.5). -/
def purifySchur {d r n : ℕ} (ψ : Op (SchurIdx d n)) : Op (SchurIdx d n × SchurIdx r n) :=
  ∑ k : KrausIdx d r n, krausOp k * ψ * (krausOp k).conjTranspose

/-- The adjoint `Φ^{d,r,†}_Purify(φ) = Σ_{λ,S,T} K_{λST}† φ K_{λST}` (p. 45). -/
def purifySchurAdj {d r n : ℕ} (φ : Op (SchurIdx d n × SchurIdx r n)) : Op (SchurIdx d n) :=
  ∑ k : KrausIdx d r n, (krausOp k).conjTranspose * φ * krausOp k

/-- `Φ^{d,r}_Purify` on `(ℂᵈ)^{⊗n}` (Figure 8): Schur transform, the Kraus map (33), inverse Schur
transform `(U^d_Schur ⊗ U^r_Schur)†`. On inputs with weight on `ℓ(λ) > r` it is trace-non-increasing
(the paper's map, p. 45). -/
def purifyMap {d r n : ℕ} (T₁ : SchurTransform d n) (T₂ : SchurTransform r n)
    (ψ : Op (Word (Fin d) n)) : Op (Word (Fin d × Fin r) n) :=
  let V : Matrix (SchurIdx d n × SchurIdx r n) (Word (Fin d × Fin r) n) ℂ := doubleU T₁ T₂
  let Φψ : Op (SchurIdx d n × SchurIdx r n) := purifySchur (r := r) (T₁.U * ψ * T₁.U.conjTranspose)
  V.conjTranspose * Φψ * V

/-! ### Quasi-purification and `Mix⁺(A_GPS)` (Figure 11, p. 38) -/

/-- `τ_λ(ρ) = (U^d_Schur ⊗ U^ℓ_Schur)† · Φ^{d,ℓ}_Purify(ρ|λ) · (U^d_Schur ⊗ U^ℓ_Schur)` with
`ℓ = ℓ(λ)`, a state on `(ℂᵈ ⊗ ℂ^ℓ)^{⊗n}` (Figure 11, step 4). -/
def tauState {d n : ℕ} (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n)
    (ρ : Op (Fin d)) (L : PartIdx n d) : Op (Word (Fin d × Fin (height L.val)) n) :=
  let V : Matrix (SchurIdx d n × SchurIdx (height L.val) n) (Word (Fin d × Fin (height L.val)) n) ℂ :=
    doubleU T (Tℓ (height L.val))
  let Φρ : Op (SchurIdx d n × SchurIdx (height L.val) n) :=
    purifySchur (r := height L.val) (postWSS T ρ L)
  V.conjTranspose * Φρ * V

/-- `E[F(λ, v)]` for `Mix⁺(A_GPS)` on `ρ^{⊗n}`: `λ` from weak Schur sampling, then `|v⟩` the outcome
of Hayashi's measurement on `τ_λ(ρ)` (Figure 11, steps 1–5). -/
def mixPlusMean {d n : ℕ} {b : Type} (T : SchurTransform d n) (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n)
    (ρ : Op (Fin d)) (F : ∀ ℓ : ℕ, (Fin d × Fin ℓ → ℂ) → Op b) : Op b :=
  wssMean T ρ fun L => hayashiMean n (tauState T Tℓ ρ L) (F (height L.val))

/-- `E[ℓ(λ)]` under weak Schur sampling on `ρ^{⊗n}`. -/
def expectedHeight {d n : ℕ} (T : SchurTransform d n) (ρ : Op (Fin d)) : ℝ :=
  wssMean T ρ fun L => (height L.val : ℝ)

/-! ### The rank-`r` Hilbert–Schmidt measure and its pretty good measurement (Appendix A) -/

/-- The rank-`r` Hilbert–Schmidt measure `μ^{d,r}_HS` (Definition A.1, p. 43): the law of
`tr_B |u⟩⟨u|` for `|u⟩` Haar-random on the unit sphere of `ℂᵈ ⊗ ℂʳ`. -/
def hsMeasure (d r : ℕ) : Measure (Op (Fin d)) :=
  (uniformPure (Fin d × Fin r)).map fun u => traceB1 (pure u)

/-- `|u⟩ ↦ tr_B |u⟩⟨u|` is measurable, so `μ^{d,r}_HS` is a genuine pushforward (a probability
measure). -/
theorem measurable_traceB1_pure (d r : ℕ) :
    Measurable fun u : Fin d × Fin r → ℂ => traceB1 (pure u) := by
  apply measurable_pi_lambda
  intro i
  apply measurable_pi_lambda
  intro j
  unfold traceB1 MixedCloning.Optimal.pure
  apply Finset.measurable_sum
  intro z _
  exact (measurable_pi_apply _).mul ((continuous_star.measurable).comp (measurable_pi_apply _))

/-- The Moore–Penrose pseudoinverse of `N^{1/2}` for PSD `N` (p. 43): `x ↦ (√x)⁻¹` on the nonzero
eigenvalues and `0` on the kernel (`(√0)⁻¹ = 0`). -/
def pinvSqrt {a : Type} [Fintype a] [DecidableEq a] (N : Op a) : Op a :=
  cfc (fun x : ℝ => (Real.sqrt x)⁻¹) N

/-- `N = ∫ σ^{⊗n} dμ^{d,r}_HS(σ)` (Eq. (29), p. 44). -/
def pgmNormalizer (d r n : ℕ) : Op (Word (Fin d) n) :=
  opIntegral (hsMeasure d r) fun σ => tensorPower n σ

/-- The density `N^{−1/2} σ^{⊗n} N^{−1/2}` of the PGM operator `M^{d,r}_HS(σ)` with respect to
`dμ^{d,r}_HS(σ)` (Eq. (28), p. 43). -/
def pgmOp (d r n : ℕ) (σ : Op (Fin d)) : Op (Word (Fin d) n) :=
  pinvSqrt (pgmNormalizer d r n) * tensorPower n σ * pinvSqrt (pgmNormalizer d r n)

/-- `Pr_PGM[σ ∈ X | ψ] = ∫_X tr(ψ · M^{d,r}_HS(σ))` (p. 44), for any operator `ψ` on `(ℂᵈ)^{⊗n}`. -/
def pgmProb (d r n : ℕ) (ψ : Op (Word (Fin d) n)) (X : Set (Op (Fin d))) : ℂ :=
  ∫ σ in X, (ψ * pgmOp d r n σ).trace ∂hsMeasure d r

/-- `Pr_{Mix(A_GPS)}[σ ∈ X | ψ] = tr(Φ^{d,r}_Purify(ψ) · ∫_Y D[n] |u⟩⟨u|^{⊗n} du)` (p. 44), `Y` the
set of `|u⟩ ∈ ℂᵈ ⊗ ℂʳ` with `tr₂ |u⟩⟨u| ∈ X`, `D = dr`. -/
def mixProb {d r n : ℕ} (T₁ : SchurTransform d n) (T₂ : SchurTransform r n)
    (ψ : Op (Word (Fin d) n)) (X : Set (Op (Fin d))) : ℂ :=
  (purifyMap T₁ T₂ ψ *
    opIntegral ((uniformPure (Fin d × Fin r)).restrict {u | traceB1 (pure u) ∈ X})
      (fun u => (symDim (Fin d × Fin r) n : ℂ) • tensorPower n (pure u))).trace

end MixedTomoReduction


