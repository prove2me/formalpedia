-- Prove2me | Definitions.hex_00.hex_e4.Def_RealTsirelson_InvariantQT
-- name    : RealTsirelson_InvariantQT
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:08.766196+00:00
-- url     : https://prove2.me/theorems/00e4a90e-d695-561c-aee7-385790e9d7ca
-- title:
--   Invariant QT, fixed-point algebras, $\mathrm{Hom}^{G,J}_{\mathbb R}$, Theorem 17's real sets and the $C_4\times G$ action
-- statement:
--   Let $U:G\to U(d)$ be a unitary representation of a group $G$, $\Gamma(A)=I\otimes\operatorname{Re}A+J\otimes\operatorname{Im}A$ (Eq. (117)), $J_d=J\otimes 1_d$ and $O(g)=\Gamma(U(g))$ (Eq. (122)).
--
--   - Invariant QT (Eqs. (115a)–(115c)): states $\rho$ and effects $0\le E\le 1$ with $U(g)XU(g)^\dagger=X$ for all $g$; CPTP maps with $\Phi\circ\mathcal U_A(g)=\mathcal U_B(g)\circ\Phi$.
--   - Fixed-point algebras (Eqs. (124a)–(124b)): $\mathfrak A^G_{\mathbb C}=\{X: U(g)XU(g)^\dagger=X\ \forall g\}$, $\mathfrak A^{G,J}_{\mathbb R}=\{Y\in M_{2d}(\mathbb R): O(g)YO(g)^T=Y\ \forall g,\ J_dYJ_d^T=Y\}$.
--   - $\mathrm{Hom}^{G,J}_{\mathbb R}(A\to B)$ (Eq. (126b)): maps $\tilde\Phi$ with $\mathcal O_B(g)\circ\tilde\Phi\circ\mathcal O_A(g)^T=\tilde\Phi$ for all $g$ and $\mathcal J_{d_B}\circ\tilde\Phi\circ\mathcal J_{d_A}^T=\tilde\Phi$, where $\mathcal O(g)$ and $\mathcal J_d$ are the conjugation channels $X\mapsto O(g)XO(g)^T$ and $X\mapsto J_dXJ_d^T$.
--   - Theorem 17's sets (Eqs. (131)–(133)): $S^{G,J}_{\mathbb R}$ (symmetric, $\ge0$, trace one, in $\mathfrak A^{G,J}_{\mathbb R}$), $E^{G,J}_{\mathbb R}$ (symmetric, $0\le F\le 1_{2d}$, in $\mathfrak A^{G,J}_{\mathbb R}$), $C^{G,J}_{\mathbb R}$ (real CPTP maps in $\mathrm{Hom}^{G,J}_{\mathbb R}$).
--   - `IsJLinear`: $\tilde\Phi(J_{d_A}Y)=J_{d_B}\tilde\Phi(Y)$ for every $Y$ commuting with $J_{d_A}$ (left multiplication by $J$ is multiplication by $i$ before realification, p. 40). `Realifies`: $\tilde\Phi\circ\Gamma=\Gamma\circ\Phi$, the relation $\tilde\Phi=\mathrm{Ad}_\Gamma(\Phi)$ of Eq. (134c) on the image of $\Gamma$.
--   - Section 4.1.4 (Eqs. (137)–(139)): the orthogonal action $(k,g)\mapsto J_d^k\,\Gamma(U(g))$ of $C_4\times G$ and the action $k\mapsto J_d^k$ of $C_4$; for an orthogonal action $O$, `StRinv`, `EffRinv`, `ChanRinv` are the RQT states, effects and channels invariant (equivariant) under it.
--
--   **Formalization Note** $\mathbb C^d$ is indexed by a finite type, $\mathbb R^{2d}$ by `Fin 2 × ι` (the $\mathbb R^2$ factor first). Representations are monoid homomorphisms into the unitary group from an arbitrary group. $C_4$ is `Multiplicative (ZMod 4)`. Complete positivity is in Kraus form over $\mathbb C$ or $\mathbb R$.
-- source:
--   arXiv:2610.06767v1, Section 4.1, Definition 13 and Eqs. (110)–(116), pp. 24–25; Definition 15 and Eqs. (117)–(127), pp. 26–28; Eqs. (131)–(133), p. 28; Eqs. (136)–(139), p. 30

import Mathlib
import Definitions.hex_fb.hex_a3.Def_RealQT_Ibar
import Definitions.hex_12.hex_b8.Def_RealQT_stdMap
import Definitions.hex_ee.hex_70.Def_RealQT_IsDensity

open scoped Kronecker Matrix ComplexOrder

namespace RealTsirelson

/-!
# Invariant quantum theory and its real image (Definitions 13 and 15, Theorem 17, Section 4.1.4)

T. Hoffreumon and M. P. Woods, *Fermions and the Tsirelson Problem in Real Quantum Theory*,
arXiv:2610.06767v1, Section 4.1, Eqs. (110)–(116) (pp. 24–25), (117)–(127) (pp. 26–28),
(131)–(133) (p. 28) and (136)–(139) (p. 30).

Let `G` be a group and `U : G → U(d)` a unitary representation. `Γ = RealQT.stdMap` is the
realification `Γ(A) = I ⊗ Re A + J ⊗ Im A` (Eq. (117)), `J_d = J ⊗ 1_d`, `O(g) = Γ(U(g))`
(Eq. (122)).

* Invariant QT (Eqs. (115a)–(115c)): `StInv U` = states with `U(g) ρ U(g)† = ρ`, `EffInv U` =
  effects `0 ≤ E ≤ 1` with `U(g) E U(g)† = E`, `ChanInv U_A U_B` = CPTP maps with
  `Φ ∘ 𝒰_A(g) = 𝒰_B(g) ∘ Φ`, for every `g`.
* Fixed-point algebras (Eqs. (124a), (124b)): `fixedC U = {X : U(g) X U(g)† = X ∀ g}`,
  `fixedR U = {Y ∈ M_{2d}(ℝ) : O(g) Y O(g)ᵀ = Y ∀ g, J_d Y J_dᵀ = Y}`.
* Real equivariant maps (Eq. (126b)): `HomR U_A U_B` = maps `Φ̃ : M_{2d_A}(ℝ) → M_{2d_B}(ℝ)` with
  `𝒪_B(g) ∘ Φ̃ ∘ 𝒪_A(g)ᵀ = Φ̃` for every `g` and `𝒥_{d_B} ∘ Φ̃ ∘ 𝒥_{d_A}ᵀ = Φ̃`, where `𝒪(g)`,
  `𝒥_d` are the **conjugation channels** `X ↦ O(g) X O(g)ᵀ`, `X ↦ J_d X J_dᵀ` (calligraphic
  letters, matrix/channel convention of p. 26; page image PDF 27).
* Theorem 17's real sets (Eqs. (131)–(133)): `SR U` (symmetric, positive, trace one, in
  `fixedR U`), `ER U` (symmetric, `0 ≤ F ≤ 1_{2d}`, in `fixedR U`), `CR U_A U_B` (real CPTP maps in
  `HomR U_A U_B`).
* `c4G U` (Section 4.1.4, Eqs. (137)–(139)): the orthogonal action `(k, g) ↦ J_d^k Γ(U(g))` of
  `C₄ × G`, `C₄ = Multiplicative (ZMod 4)`; `StRinv O`, `EffRinv O`, `ChanRinv O_A O_B` are the RQT
  states, effects and channels invariant (equivariant) under an orthogonal action `O`, i.e. the
  superselected RQT `RQT^inv`.
* `IsJLinear Φ̃`: `Φ̃(J_{d_A} Y) = J_{d_B} Φ̃(Y)` for every `Y` commuting with `J_{d_A}` — left
  multiplication by `J` is multiplication by `i` before realification (p. 40, after Eq. (181)).
* `Realifies Φ̃ Φ`: `Φ̃ ∘ Γ = Γ ∘ Φ`, the relation `Φ̃ = Ad_Γ(Φ) = Γ ∘ Φ ∘ Γ⁻¹` on the image of `Γ`
  (Eq. (134c)).

**Formalization Note.**
* `ℂ^d` is indexed by a finite type `ι`, `ℝ^{2d}` by `Fin 2 × ι` (the `ℝ²` factor first), as in
  `RealQT.stdMap`. Representations are monoid homomorphisms `G →* Matrix.unitaryGroup ι ℂ` from an
  arbitrary group `G` (the source says "Lie or finite", and "compact" in Section 4.1.4).
* Channels are functions on matrices; complete positivity is `RealQT.IsCP` (Kraus form) over `ℂ`
  or `ℝ`, which is equivalent to complete positivity over either field.
-/

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- `J_d = J ⊗ 1_d` (Eq. (117)). -/
noncomputable def Jd (ι : Type*) [DecidableEq ι] : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  RealQT.J2 ⊗ₖ (1 : Matrix ι ι ℝ)

/-- The orthogonal representation `O(g) = Γ(U(g))` (Eq. (122)). -/
noncomputable def orthRep {G : Type*} [Group G] (U : G →* Matrix.unitaryGroup ι ℂ) (g : G) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  RealQT.stdMap (U g : Matrix ι ι ℂ)

/-- The complex fixed-point algebra `𝔄^G_ℂ` (Eq. (124a)). -/
def fixedC {G : Type*} [Group G] (U : G →* Matrix.unitaryGroup ι ℂ) : Set (Matrix ι ι ℂ) :=
  {X | ∀ g, (U g : Matrix ι ι ℂ) * X * star (U g : Matrix ι ι ℂ) = X}

/-- The real fixed-point algebra `𝔄^{G,J}_ℝ` (Eq. (124b)). -/
noncomputable def fixedR {G : Type*} [Group G] (U : G →* Matrix.unitaryGroup ι ℂ) :
    Set (Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) :=
  {Y | (∀ g, orthRep U g * Y * (orthRep U g)ᵀ = Y) ∧ Jd ι * Y * (Jd ι)ᵀ = Y}

/-- Invariant states `St_{QT^inv_G}(A)` (Eq. (115a)). -/
def StInv {G : Type*} [Group G] (U : G →* Matrix.unitaryGroup ι ℂ) : Set (Matrix ι ι ℂ) :=
  {ρ | RealQT.IsDensity ρ ∧ ρ ∈ fixedC U}

/-- Invariant effects `Eff_{QT^inv_G}(A)` (Eq. (115b)). -/
def EffInv {G : Type*} [Group G] (U : G →* Matrix.unitaryGroup ι ℂ) : Set (Matrix ι ι ℂ) :=
  {E | RealQT.IsEffect E ∧ E ∈ fixedC U}

/-- Equivariant channels `Chan_{QT^inv_G}(A → B)`: CPTP with `Φ ∘ 𝒰_A(g) = 𝒰_B(g) ∘ Φ`
(Eq. (115c)). -/
def ChanInv {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) : Set (Matrix ι ι ℂ → Matrix κ κ ℂ) :=
  {Φ | RealQT.IsCPTP Φ ∧ ∀ g X,
      Φ ((UA g : Matrix ι ι ℂ) * X * star (UA g : Matrix ι ι ℂ)) =
        (UB g : Matrix κ κ ℂ) * Φ X * star (UB g : Matrix κ κ ℂ)}

/-- Real equivariant maps `Hom^{G,J}_ℝ(A → B)` (Eq. (126b)): `𝒪_B(g) ∘ Φ̃ ∘ 𝒪_A(g)ᵀ = Φ̃` for every
`g` and `𝒥_{d_B} ∘ Φ̃ ∘ 𝒥_{d_A}ᵀ = Φ̃`, with `𝒪(g)ᵀ(X) = O(g)ᵀ X O(g)`, `𝒥ᵀ(X) = J_dᵀ X J_d`. -/
noncomputable def HomR {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) :
    Set (Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ) :=
  {Φ | (∀ g X, orthRep UB g * Φ ((orthRep UA g)ᵀ * X * orthRep UA g) * (orthRep UB g)ᵀ = Φ X) ∧
      ∀ X, Jd κ * Φ ((Jd ι)ᵀ * X * Jd ι) * (Jd κ)ᵀ = Φ X}

/-- `S^{G,J}_ℝ(A)` (Eq. (131)). -/
noncomputable def SR {G : Type*} [Group G] (U : G →* Matrix.unitaryGroup ι ℂ) :
    Set (Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) :=
  {σ | σ ∈ fixedR U ∧ σᵀ = σ ∧ σ.PosSemidef ∧ σ.trace = 1}

/-- `E^{G,J}_ℝ(A)` (Eq. (132)): `0 ≤ F ≤ 1_{2d}`. -/
noncomputable def ER {G : Type*} [Group G] (U : G →* Matrix.unitaryGroup ι ℂ) :
    Set (Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ) :=
  {F | F ∈ fixedR U ∧ Fᵀ = F ∧ F.PosSemidef ∧ (1 - F).PosSemidef}

/-- `C^{G,J}_ℝ(A → B)` (Eq. (133)): real CPTP maps in `Hom^{G,J}_ℝ(A → B)`. -/
noncomputable def CR {G : Type*} [Group G] (UA : G →* Matrix.unitaryGroup ι ℂ)
    (UB : G →* Matrix.unitaryGroup κ ℂ) :
    Set (Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ) :=
  {Φ | Φ ∈ HomR UA UB ∧ RealQT.IsCPTP Φ}

/-- `Φ̃` is `J`-linear: `Φ̃(J_{d_A} Y) = J_{d_B} Φ̃(Y)` for every `Y` commuting with `J_{d_A}`. -/
noncomputable def IsJLinear
    (Φ : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ) : Prop :=
  ∀ Y, Jd ι * Y = Y * Jd ι → Φ (Jd ι * Y) = Jd κ * Φ Y

/-- `Φ̃` realifies `Φ`: `Φ̃ ∘ Γ = Γ ∘ Φ` (the relation `Φ̃ = Ad_Γ(Φ)` of Eq. (134c) on the image
of `Γ`). -/
def Realifies (Φt : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ → Matrix (Fin 2 × κ) (Fin 2 × κ) ℝ)
    (Φ : Matrix ι ι ℂ → Matrix κ κ ℂ) : Prop :=
  ∀ X, Φt (RealQT.stdMap X) = RealQT.stdMap (Φ X)

/-- The orthogonal action `(k, g) ↦ J_d^k Γ(U(g))` of `C₄ × G` (Eqs. (137)–(139)),
`C₄ = Multiplicative (ZMod 4)`. -/
noncomputable def c4G {G : Type*} [Group G] (U : G →* Matrix.unitaryGroup ι ℂ)
    (h : Multiplicative (ZMod 4) × G) : Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  Jd ι ^ (Multiplicative.toAdd h.1).val * orthRep U h.2

/-- The orthogonal action `k ↦ J_d^k` of `C₄` alone (Eqs. (137)–(138)). -/
noncomputable def c4 (ι : Type*) [Fintype ι] [DecidableEq ι] (k : Multiplicative (ZMod 4)) :
    Matrix (Fin 2 × ι) (Fin 2 × ι) ℝ :=
  Jd ι ^ (Multiplicative.toAdd k).val

/-- States of the RQT superselected by an orthogonal action `O` of a group `H`. -/
def StRinv {H : Type*} {ι' : Type*} [Fintype ι'] (O : H → Matrix ι' ι' ℝ) :
    Set (Matrix ι' ι' ℝ) :=
  {σ | RealQT.IsDensity σ ∧ ∀ h, O h * σ * (O h)ᵀ = σ}

/-- Effects of the RQT superselected by an orthogonal action `O` of a group `H`. -/
def EffRinv {H : Type*} {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (O : H → Matrix ι' ι' ℝ) :
    Set (Matrix ι' ι' ℝ) :=
  {F | RealQT.IsEffect F ∧ ∀ h, O h * F * (O h)ᵀ = F}

/-- Channels of the RQT superselected by orthogonal actions `O_A`, `O_B` of a group `H`:
real CPTP maps with `Φ̃ ∘ 𝒪_A(h) = 𝒪_B(h) ∘ Φ̃`. -/
def ChanRinv {H : Type*} {ι' κ' : Type*} [Fintype ι'] [Fintype κ']
    (OA : H → Matrix ι' ι' ℝ) (OB : H → Matrix κ' κ' ℝ) :
    Set (Matrix ι' ι' ℝ → Matrix κ' κ' ℝ) :=
  {Φ | RealQT.IsCPTP Φ ∧ ∀ h X, Φ (OA h * X * (OA h)ᵀ) = OB h * Φ X * (OB h)ᵀ}

end RealTsirelson


