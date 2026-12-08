-- Prove2me | Definitions.hex_69.hex_8b.Def_UnivCorrDetect_Correlations
-- name    : UnivCorrDetect_Correlations
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:16:18.076355+00:00
-- url     : https://prove2.me/theorems/698b1cc6-fee0-5766-ba9b-d0becaecdf80
-- title:
--   Marginals of multipartite states, total correlation $I[S]$ (6), the pair marginals $\rho_{B_lC_l}$, and conditional mutual information
-- statement:
--   Logarithms are base 2; $S$ is the von Neumann entropy (published `QAlgorithms.vnEntropy`), and $I(A:B)=S(A)+S(B)-S(AB)$ (Eq. (5)) is the published `DattaDiscord.mutualInfo`.
--
--   * For a state on $A_1\otimes\cdots\otimes A_L$ (index type $\prod_lX_l$): $\rho_{A_l}=\operatorname{Tr}_{\setminus A_l}\rho$ and $\rho_{A_S}=\operatorname{Tr}_{\setminus A_S}\rho$ for $S\subseteq[L]$.
--   * **Total correlation** (Eq. (6)): $I[S]_\rho=\sum_{l\in S}S(A_l)_\rho-S(A_S)_\rho$, which equals $D(\rho_{A_S}\|\bigotimes_{l\in S}\rho_{A_l})$.
--   * For a state on $(B_1\cdots B_L)\otimes(C_1\cdots C_L)$, $\rho_{B_lC_l}$ is its marginal on $B_l\otimes C_l$.
--   * **Conditional mutual information** of a state on $(U\otimes B)\otimes C$: $I(U:B|C)_\rho=S(UC)+S(BC)-S(UBC)-S(C)$.
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Section II.A, Eqs. (1), (5), (6), p. 3; Theorem 14, p. 15

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic
import Definitions.hex_f2.hex_89.Def_QAlgorithms_Defs_Ensemble
import Definitions.hex_8e.hex_0c.Def_DattaDiscord_mutualInfo

/-!
# Entropic correlation measures

arXiv:2609.29954v1, Section II.A, Eqs. (1), (5), (6) (p. 3); conditional mutual information used in
Theorem 14 (p. 15). Logarithms are base 2.

* `S(ρ) = −Tr ρ log ρ` is the published `QAlgorithms.vnEntropy` (bits, `0 log 0 = 0`).
* `I(A:B)_ρ = S(A) + S(B) − S(AB)` (Eq. (5), right-hand side) is the published
  `DattaDiscord.mutualInfo`.
* For an `L`-partite state on `∀ l, X l`, `marginalOne l ρ = Tr_{\A_l} ρ` and
  `marginalSet S ρ = Tr_{\A_S} ρ`, indexed by `∀ l : S, X l`.
* Total correlation (Eq. (6), right-hand side): `I[S]_ρ = Σ_{l∈S} S(A_l)_ρ − S(A_S)_ρ`.
* Conditional mutual information on `(U × B) × C`:
  `I(U:B|C)_ρ = S(UC) + S(BC) − S(UBC) − S(C)`.
-/

namespace UnivCorrDetect

open Matrix

section Multi

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)]

open Classical in
/-- The single-party marginal `Tr_{\A_l} ρ` of a multipartite matrix on `∀ i, X i`. -/
noncomputable def marginalOne (l : ι) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Matrix (X l) (X l) ℂ :=
  Matrix.of fun x x' => ∑ u, ∑ v,
    if u l = x ∧ v l = x' ∧ ∀ m, m ≠ l → u m = v m then ρ u v else 0

open Classical in
/-- The marginal `Tr_{\A_S} ρ` on the parties in `S`, indexed by `∀ l : S, X l`. -/
noncomputable def marginalSet (S : Finset ι) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) :
    Matrix (∀ l : S, X l) (∀ l : S, X l) ℂ :=
  Matrix.of fun x x' => ∑ u, ∑ v,
    if (∀ m : S, u m = x m) ∧ (∀ m : S, v m = x' m) ∧ (∀ m, m ∉ S → u m = v m)
    then ρ u v else 0

/-- The total correlation `I[S]_ρ = Σ_{l∈S} S(A_l)_ρ − S(A_S)_ρ` (Eq. (6)), base 2. -/
noncomputable def totalCorrelation (S : Finset ι) (ρ : Matrix (∀ i, X i) (∀ i, X i) ℂ) : ℝ :=
  ∑ l ∈ S, QAlgorithms.vnEntropy (marginalOne l ρ) - QAlgorithms.vnEntropy (marginalSet S ρ)

end Multi

section Pair

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B C : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Regroup a matrix on `(B_1 ⊗ ⋯ ⊗ B_L) ⊗ (C_1 ⊗ ⋯ ⊗ C_L)` as one on `(B_1C_1) ⊗ ⋯ ⊗ (B_LC_L)`. -/
def regroupPairs (ρ : Matrix ((∀ i, B i) × (∀ i, C i)) ((∀ i, B i) × (∀ i, C i)) ℂ) :
    Matrix (∀ i, B i × C i) (∀ i, B i × C i) ℂ :=
  ρ.submatrix (fun f => (fun i => (f i).1, fun i => (f i).2))
    (fun f => (fun i => (f i).1, fun i => (f i).2))

/-- The marginal `ρ_{B_l C_l}` of a matrix on `(B_1 ⊗ ⋯ ⊗ B_L) ⊗ (C_1 ⊗ ⋯ ⊗ C_L)`. -/
noncomputable def pairMarginal (l : ι)
    (ρ : Matrix ((∀ i, B i) × (∀ i, C i)) ((∀ i, B i) × (∀ i, C i)) ℂ) :
    Matrix (B l × C l) (B l × C l) ℂ :=
  marginalOne (X := fun i => B i × C i) l (regroupPairs ρ)

end Pair

section Cond

variable {u b c : Type} [Fintype u] [Fintype b] [Fintype c] [DecidableEq u] [DecidableEq b]
  [DecidableEq c]

/-- The `UC` marginal of a matrix on `(U × B) × C`. -/
def margUC (ρ : Matrix ((u × b) × c) ((u × b) × c) ℂ) : Matrix (u × c) (u × c) ℂ :=
  Matrix.of fun i j => ∑ y, ρ ((i.1, y), i.2) ((j.1, y), j.2)

/-- The `BC` marginal of a matrix on `(U × B) × C`. -/
def margBC (ρ : Matrix ((u × b) × c) ((u × b) × c) ℂ) : Matrix (b × c) (b × c) ℂ :=
  Matrix.of fun i j => ∑ x, ρ ((x, i.1), i.2) ((x, j.1), j.2)

/-- The conditional mutual information `I(U:B|C)_ρ = S(UC) + S(BC) − S(UBC) − S(C)`, base 2. -/
noncomputable def condMutualInfo (ρ : Matrix ((u × b) × c) ((u × b) × c) ℂ) : ℝ :=
  QAlgorithms.vnEntropy (margUC ρ) + QAlgorithms.vnEntropy (margBC ρ)
    - QAlgorithms.vnEntropy ρ - QAlgorithms.vnEntropy (QAlgorithms.traceLeft ρ)

end Cond

end UnivCorrDetect


