-- Prove2me | Definitions.hex_5d.hex_d2.Def_QCapStrongConverse_Codes
-- name    : QCapStrongConverse_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:07:38.172488+00:00
-- url     : https://prove2.me/theorems/5dd2094e-4fc6-5895-a206-1ef63fa10357
-- title:
--   Entanglement-generation and classical codes, $F_{eg}$, $P_s$, $F^\star_{eg}(n,r)$, $P^\star_s(n,r)$ and the exponent sequences
-- statement:
--   * A channel (CPTP map) in Kraus form, $\mathcal D(\rho)=\sum_jK_j\rho K_j^\dagger$ with $\sum_jK_j^\dagger K_j=1$, and $\mathrm{id}_R\otimes\mathcal D$.
--   * An $(n,M)$ **entanglement-generation code** is a density operator $\rho_{RA^n}$ on `Fin M × (Fin n → A)` ($\rho_R$ unrestricted) and a decoder $\mathcal D:B^n\to B_0=$ `Fin M`; $F_{eg}=\mathrm{Tr}[\Phi_{RB_0}(\mathrm{id}_R\otimes\mathcal D\circ\mathcal N^{\otimes n})(\rho_{RA^n})]$ (3), $\Phi$ the maximally entangled state of rank $M$ (squared fidelity).
--   * An $(n,M)$ **classical code** is $M$ density operators $\rho^m$ on $A^n$ and a POVM $\{D_m\}$ on $B^n$; $P_s=\frac1M\sum_m\mathrm{Tr}[\mathcal N^{\otimes n}(\rho^m)D_m]$ (10).
--   * $F^\star_{eg}(n,r)$ and $P^\star_s(n,r)$: suprema over all codes with $M\ge2^{nr}$ (p. 7); `egExpSeq U r k` $=-\frac1{k+1}\log_2F^\star_{eg}(k+1,r)$ and `cExpSeq U r k` likewise, whose limits are $E_{sc,eg}(r,\mathcal N)$ (22) and $E_{sc,c}(r,\mathcal N)$ (23).
--
--   **Formalization Note** Both suprema are over nonempty sets of numbers in $[0,1]$ (for $A$ nonempty), so the real `sSup` is the paper's supremum. Inputs may be entangled across the $n$ uses. The strong-converse exponents are not defined as numbers: every statement asserts convergence of the sequences with `Tendsto`, which includes existence of the limit.
-- source:
--   Hao-Chung Cheng and Marco Tomamichel, No information transmission through quantum channels above capacity, arXiv:2609.08998v1, Eq. (3), p. 3; Eq. (10), p. 4; Eqs. (22)-(23), p. 7

import Mathlib
import Definitions.hex_19.hex_db.Def_QCapStrongConverse_Basic
import Definitions.hex_f4.hex_e0.Def_QCapStrongConverse_Channels

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace QCapStrongConverse

/-!
# Codes, fidelity, success probability and optimal performances

Cheng–Tomamichel, arXiv:2609.08998v1, Eq. (3), p. 3; Eq. (10), p. 4; Eqs. (22)–(23), p. 7.

* A **channel** (CPTP map) `X → Y` is given by Kraus operators `K_j : Y × X`, `Σ_j K_j†K_j = 1`
  (every finite-dimensional CPTP map has finitely many Kraus operators); `id_R ⊗ 𝒟` acts as
  `Σ_j (1_R ⊗ K_j) ρ (1_R ⊗ K_j)†`.
* An **(n, M) entanglement-generation code** is a density operator `ρ_{RAⁿ}` on
  `Fin M × (Fin n → A)` (reference `R = Fin M`, `ρ_R` unrestricted) and a decoder
  `𝒟 : Bⁿ → B₀ = Fin M`; its squared generation fidelity is
  `F_eg = Tr[Φ_{RB₀} (id_R ⊗ 𝒟 ∘ 𝒩^{⊗n})(ρ_{RAⁿ})]` (3), `Φ` maximally entangled of rank `M`.
* An **(n, M) classical code** is `M` density operators `ρ^m` on `Aⁿ` (arbitrary, possibly
  entangled across uses) and a POVM `{D_m}` on `Bⁿ`; its average success probability is
  `P_s = (1/M) Σ_m Tr[𝒩^{⊗n}(ρ^m) D_m]` (10).
* `F⋆_eg(n, r)`, `P⋆_s(n, r)` are the suprema over all codes with `M ≥ 2^{nr}` (p. 7); both sets of
  values lie in `[0, 1]` and are nonempty (`A` nonempty), so the real suprema are the paper's.
-/

variable {A B E R X Y : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype E] [DecidableEq E] [Fintype R] [DecidableEq R] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y]

/-- A quantum channel (CPTP map) `X → Y` in Kraus form. -/
structure KrausChannel (X Y : Type*) [Fintype X] [DecidableEq X] [Fintype Y] where
  /-- number of Kraus operators -/
  k : ℕ
  /-- Kraus operators -/
  K : Fin k → Matrix Y X ℂ
  /-- trace preservation `Σ_j K_j† K_j = 1` -/
  tp : ∑ j, (K j)ᴴ * K j = 1

/-- `𝒟(ρ) = Σ_j K_j ρ K_j†`. -/
def KrausChannel.apply (D : KrausChannel X Y) (ρ : Matrix X X ℂ) : Matrix Y Y ℂ :=
  ∑ j, D.K j * ρ * (D.K j)ᴴ

/-- `(id_R ⊗ 𝒟)(ρ_{RX})`. -/
def KrausChannel.applyRight (D : KrausChannel X Y) (ρ : Matrix (R × X) (R × X) ℂ) :
    Matrix (R × Y) (R × Y) ℂ :=
  ∑ j, ((1 : Matrix R R ℂ) ⊗ₖ D.K j) * ρ * ((1 : Matrix R R ℂ) ⊗ₖ D.K j)ᴴ

/-- The maximally entangled state `Φ_{RB₀} = |Φ⟩⟨Φ|`, `|Φ⟩ = M^{−1/2} Σ_j |j⟩|j⟩`. -/
def maxEnt (M : ℕ) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  fun i j => if i.1 = i.2 ∧ j.1 = j.2 then (1 / (M : ℂ)) else 0

/-- Squared entanglement-generation fidelity (3) of the code `(ρ_{RAⁿ}, 𝒟)` over `𝒩^{⊗n}`. -/
def egFidelity (U : Matrix (B × E) A ℂ) (n M : ℕ)
    (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ)
    (D : KrausChannel (Fin n → B) (Fin M)) : ℝ :=
  (Matrix.trace (maxEnt M * D.applyRight (chanRef (tensorPow U n) ρ))).re

/-- A POVM: positive semidefinite elements summing to the identity. -/
def IsPOVM {M : ℕ} (D : Fin M → Matrix Y Y ℂ) : Prop :=
  (∀ m, (D m).PosSemidef) ∧ ∑ m, D m = 1

/-- Average success probability (10) of the classical code `({ρ^m}, {D_m})` over `𝒩^{⊗n}`. -/
def successProb (U : Matrix (B × E) A ℂ) (n M : ℕ) (ρ : Fin M → Matrix (Fin n → A) (Fin n → A) ℂ)
    (D : Fin M → Matrix (Fin n → B) (Fin n → B) ℂ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m, (Matrix.trace (chan (tensorPow U n) (ρ m) * D m)).re

/-- `F⋆_eg(n, r)`: the supremal entanglement-generation fidelity over all `(n, M)` codes with
`M ≥ 2^{nr}` (p. 7). -/
def Fstar (U : Matrix (B × E) A ℂ) (n : ℕ) (r : ℝ) : ℝ :=
  sSup {F : ℝ | ∃ (M : ℕ) (ρ : Matrix (Fin M × (Fin n → A)) (Fin M × (Fin n → A)) ℂ)
    (D : KrausChannel (Fin n → B) (Fin M)),
      (2 : ℝ) ^ ((n : ℝ) * r) ≤ M ∧ IsDensity ρ ∧ F = egFidelity U n M ρ D}

/-- `P⋆_s(n, r)`: the supremal average success probability over all `(n, M)` classical codes with
`M ≥ 2^{nr}` (p. 7). -/
def Pstar (U : Matrix (B × E) A ℂ) (n : ℕ) (r : ℝ) : ℝ :=
  sSup {P : ℝ | ∃ (M : ℕ) (ρ : Fin M → Matrix (Fin n → A) (Fin n → A) ℂ)
    (D : Fin M → Matrix (Fin n → B) (Fin n → B) ℂ),
      (2 : ℝ) ^ ((n : ℝ) * r) ≤ M ∧ (∀ m, IsDensity (ρ m)) ∧ IsPOVM D ∧
        P = successProb U n M ρ D}

/-- The sequence `−(1/n) log₂ F⋆_eg(n, r)`, indexed from `n = 1` (`k ↦ n = k + 1`); its limit is
`E_sc,eg(r, 𝒩)` (22). -/
def egExpSeq (U : Matrix (B × E) A ℂ) (r : ℝ) (k : ℕ) : ℝ :=
  -(1 / ((k : ℝ) + 1)) * Real.logb 2 (Fstar U (k + 1) r)

/-- The sequence `−(1/n) log₂ P⋆_s(n, r)`, indexed from `n = 1`; its limit is `E_sc,c(r, 𝒩)` (23). -/
def cExpSeq (U : Matrix (B × E) A ℂ) (r : ℝ) (k : ℕ) : ℝ :=
  -(1 / ((k : ℝ) + 1)) * Real.logb 2 (Pstar U (k + 1) r)

end QCapStrongConverse


