-- Prove2me | Definitions.hex_91.hex_87.Def_SharpQCap_AntidegradableWeight
-- name    : SharpQCap_AntidegradableWeight
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:11:05.586814+00:00
-- url     : https://prove2.me/theorems/918700b9-865f-585d-b100-0cdbf06d39c9
-- title:
--   Antidegradable weight $w_{AD}$, $U_{AD}$, the Choi operator $J_{\mathcal N}$, the SDP (45), $\lambda_{\min}$, $\tau^{-1/2}$ and the flagged channel (43)
-- statement:
--   1. $W(\mathcal N)=\{w\in[0,1]:\mathcal N=w\mathcal A+(1-w)\mathcal S,\ \mathcal A\text{ antidegradable},\ \mathcal S\text{ a channel}\}$ and the **antidegradable weight** $w_{AD}(\mathcal N)=\sup W(\mathcal N)$ (Eq. (41)); $U_{AD}(\mathcal N)=(1-w_{AD}(\mathcal N))\log_2\min\{|A'|,|B|\}$ (Eq. (42)).
--   2. The unnormalized **Choi operator** $J_{\mathcal N}=\sum_{i,j}|i\rangle\langle j|\otimes\mathcal N(|i\rangle\langle j|)=d_A(\mathrm{id}_A\otimes\mathcal N)(\Phi_{AA'})$ on $A\otimes B$, $A\simeq A'$ (Eq. (44)).
--   3. The feasible set of the SDP (45): $w\in[0,1]$ for which there are $Y_{AB}$ and $X_{ABB'}$ with $0\le Y\le J_{\mathcal N}$, $\mathrm{Tr}_BY=wI_A$, $X\ge0$, $\mathrm{Tr}_{B'}X=Y$, $F_{BB'}XF_{BB'}=X$ ($F_{BB'}$ the swap).
--   4. For Hermitian $A=U\,\mathrm{diag}(\lambda)U^\dagger$, $A^s=U\,\mathrm{diag}(\lambda^s)U^\dagger$; $\lambda_{\min}(H)=\max\{\mu:H-\mu I\ge0\}$.
--   5. The **flagged channel** (Eq. (43)) of channels $\mathcal K_0:A'\to B^{(0)}$, $\mathcal K_1:A'\to B^{(1)}$ and $q,w\ge0$, $q+w=1$: $\mathcal F(\rho)=q\,\mathcal K_0(\rho)\otimes|0\rangle\langle0|_C+w\,\mathcal K_1(\rho)\otimes|1\rangle\langle1|_C$ with output $(B^{(0)}\oplus B^{(1)})\otimes C$.
--
--   **Formalization Note.** $w_{AD}$ is the real supremum of $W(\mathcal N)\subseteq[0,1]$ (bounded above); that $0\in W(\mathcal N)$ and the supremum is attained is the separate milestone Eq. (41). Positive semidefiniteness includes Hermiticity, so $Y=Y^\dagger$, $X=X^\dagger$ are implied. $\lambda_{\min}$ is used only on Hermitian matrices on a nonempty index, where it is the smallest eigenvalue. The flagged output $B^{(0)}\oplus B^{(1)}$ is the sum type with its two embeddings made explicit; $q=0$ and $w=0$ are allowed.
-- source:
--   Kondra, Brinster, Kampermann, Bruß, Wyderka, Sharp Quantum Capacity Thresholds, arXiv:2608.01308v1, Sec. V, Eqs. (41)–(46), pp. 7–8

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_90.hex_ff.Def_SharpQCap_Channels

/-!
# Antidegradable weight, `U_AD`, Choi operator, the SDP (45), and flagged channels

Kondra, Brinster, Kampermann, Bruß, Wyderka, arXiv:2608.01308v1, Sec. V, pp. 7–8:

* (41) "`w_AD(N) := max_{w,A,S} w` subject to `N = wA + (1 − w)S`, `0 ≤ w ≤ 1`, `A` antidegradable,
  `S` a channel."
* (42) "`q := 1 − w_AD(N)`, … `U_AD(N) := q log min{|A′|, |B|}`."
* (43) "the flagged channel `F(ρ) := q K₀(ρ) ⊗ |0⟩⟨0|_C + w K₁(ρ) ⊗ |1⟩⟨1|_C` … If `B(0)` and
  `B(1)` are different, we regard both as subspaces of `B(0) ⊕ B(1)` and omit the corresponding
  embeddings."
* (44) "the unnormalized Choi operator `J_N := d_A (id_A ⊗ N)(Φ_{AA′})`, so that `Tr_B J_N = I_A`."
* (45) "With `B′ ≃ B` and `F_{BB′}` the swap, `w_AD(N)` is the optimum over `w ∈ ℝ`,
  `Y_{AB} = Y_{AB}†`, and `X_{ABB′} = X_{ABB′}†` of: maximize `w` subject to `0 ≤ w ≤ 1`,
  `0 ≤ Y_{AB} ≤ J_N`, `Tr_B Y_{AB} = w I_A`, `X_{ABB′} ≥ 0`, `Tr_{B′} X_{ABB′} = Y_{AB}`,
  `F_{BB′} X_{ABB′} F_{BB′} = X_{ABB′}`."
* (46) "`0 < w ≤ min{1, λ_min[(I_A ⊗ τ_B^{−1/2}) J_N (I_A ⊗ τ_B^{−1/2})]}`".

`w_AD` is defined as the supremum (in `ℝ`) of the feasible set `adWeightSet N ⊆ [0, 1]`; that the
supremum is a maximum, and that `0` is feasible, is the separate statement Eq. (41) of the
mission. The system `A ≃ A′` is identified with `A′`; `log` is base 2.
-/

open Matrix
open scoped Kronecker ComplexOrder

namespace SharpQCap

open WildeQIT

section

variable {A' B : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]

/-- The feasible weights of (41): `w ∈ [0, 1]` with `N = w A + (1 − w) S` (as maps on all
operators) for an antidegradable channel `A` and a channel `S`. -/
def adWeightSet (N : QChannel A' B) : Set ℝ :=
  {w | 0 ≤ w ∧ w ≤ 1 ∧ ∃ A S : QChannel A' B, IsAntidegradable A ∧
    ∀ X : Matrix A' A' ℂ, N.apply X = (w : ℂ) • A.apply X + ((1 - w : ℝ) : ℂ) • S.apply X}

/-- **Antidegradable weight** `w_AD(N)` (Eq. (41)): the supremum of `adWeightSet N`, a subset of
`[0, 1]` (so bounded above). -/
noncomputable def wAD (N : QChannel A' B) : ℝ :=
  sSup (adWeightSet N)

/-- `U_AD(N) = (1 − w_AD(N)) log₂ min{|A′|, |B|}` (Eq. (42)). -/
noncomputable def UAD (N : QChannel A' B) : ℝ :=
  (1 - wAD N) * Real.logb 2 (min (Fintype.card A' : ℝ) (Fintype.card B))

/-- The unnormalized **Choi operator** `J_N = ∑_{i,j} |i⟩⟨j| ⊗ N(|i⟩⟨j|) = d_A (id ⊗ N)(Φ_{AA′})`
on `A ⊗ B` (Eq. (44)), `A ≃ A′`. -/
def choi (N : QChannel A' B) : Matrix (A' × B) (A' × B) ℂ :=
  Matrix.of fun p q => N.apply (Matrix.single p.1 q.1 1) p.2 q.2

/-- `Tr_{B′}` of an operator on `A ⊗ B ⊗ B′` (indexed by `A′ × (B × B)`, `B′` last). -/
def ptraceLast (X : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) : Matrix (A' × B) (A' × B) ℂ :=
  Matrix.of fun p q => ∑ c, X (p.1, (p.2, c)) (q.1, (q.2, c))

/-- `F_{BB′} X F_{BB′}`, conjugation by the swap of `B` and `B′`. -/
def swapConj (X : Matrix (A' × (B × B)) (A' × (B × B)) ℂ) : Matrix (A' × (B × B)) (A' × (B × B)) ℂ :=
  Matrix.of fun p q => X (p.1, (p.2.2, p.2.1)) (q.1, (q.2.2, q.2.1))

/-- The feasible values `w` of the semidefinite program (45). (Positive semidefiniteness in
Mathlib includes Hermiticity, so `Y = Y†`, `X = X†` are part of `0 ≤ Y`, `X ≥ 0`.) -/
def sdpSet (N : QChannel A' B) : Set ℝ :=
  {w | 0 ≤ w ∧ w ≤ 1 ∧ ∃ (Y : Matrix (A' × B) (A' × B) ℂ)
      (X : Matrix (A' × (B × B)) (A' × (B × B)) ℂ),
    Y.PosSemidef ∧ (choi N - Y).PosSemidef ∧ partialTraceRight Y = (w : ℂ) • 1 ∧
      X.PosSemidef ∧ ptraceLast X = Y ∧ swapConj X = X}

end

/-- The real power `A^s = U diag(λᵢ^s) U†` of a Hermitian matrix with spectral decomposition
`A = U diag(λ) U†` (used with `s = −1/2` for a positive definite `τ`). -/
noncomputable def hermRpow {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    (hA : A.IsHermitian) (s : ℝ) : Matrix n n ℂ :=
  (hA.eigenvectorUnitary : Matrix n n ℂ) *
    Matrix.diagonal (fun i => (((hA.eigenvalues i) ^ s : ℝ) : ℂ)) *
    star (hA.eigenvectorUnitary : Matrix n n ℂ)

/-- The smallest eigenvalue `λ_min(H)` of a Hermitian matrix on a nonempty index type, as the
largest `μ` with `H − μ I ≥ 0`. -/
noncomputable def lambdaMin {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) : ℝ :=
  sSup {μ : ℝ | (H - (μ : ℂ) • (1 : Matrix n n ℂ)).PosSemidef}

/-! ### Flagged channels -/

/-- The embedding `B₀ → (B₀ ⊕ B₁) ⊗ C`, `|b⟩ ↦ |b⟩ ⊗ |0⟩_C`. -/
def flagEmb0 (B₀ B₁ : Type) [DecidableEq B₀] [DecidableEq B₁] :
    Matrix ((B₀ ⊕ B₁) × Fin 2) B₀ ℂ :=
  Matrix.of fun bc b => if bc = (Sum.inl b, 0) then 1 else 0

/-- The embedding `B₁ → (B₀ ⊕ B₁) ⊗ C`, `|b⟩ ↦ |b⟩ ⊗ |1⟩_C`. -/
def flagEmb1 (B₀ B₁ : Type) [DecidableEq B₀] [DecidableEq B₁] :
    Matrix ((B₀ ⊕ B₁) × Fin 2) B₁ ℂ :=
  Matrix.of fun bc b => if bc = (Sum.inr b, 1) then 1 else 0

lemma flagEmb0_iso (B₀ B₁ : Type) [Fintype B₀] [Fintype B₁] [DecidableEq B₀] [DecidableEq B₁] :
    (flagEmb0 B₀ B₁)ᴴ * flagEmb0 B₀ B₁ = 1 := by
  ext a b
  simp [flagEmb0, Matrix.mul_apply, Matrix.one_apply, eq_comm]

lemma flagEmb1_iso (B₀ B₁ : Type) [Fintype B₀] [Fintype B₁] [DecidableEq B₀] [DecidableEq B₁] :
    (flagEmb1 B₀ B₁)ᴴ * flagEmb1 B₀ B₁ = 1 := by
  ext a b
  simp [flagEmb1, Matrix.mul_apply, Matrix.one_apply, eq_comm]

lemma iso_kraus_sum {A' B C : Type} [Fintype A'] [DecidableEq A'] [Fintype B] [DecidableEq B]
    [Fintype C] (K : QChannel A' B) (E : Matrix C B ℂ) (hE : Eᴴ * E = 1) (s : ℝ) (hs : 0 ≤ s) :
    ∑ i, ((Real.sqrt s : ℂ) • (E * K.K i))ᴴ * ((Real.sqrt s : ℂ) • (E * K.K i)) = (s : ℂ) • 1 := by
  have h : ∀ i, ((Real.sqrt s : ℂ) • (E * K.K i))ᴴ * ((Real.sqrt s : ℂ) • (E * K.K i))
      = (s : ℂ) • ((K.K i)ᴴ * K.K i) := by
    intro i
    rw [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_assoc, ← Matrix.mul_assoc Eᴴ, hE, Matrix.one_mul, RCLike.star_def,
      Complex.conj_ofReal, cSqrt_mul_self hs]
  simp only [h, ← Finset.smul_sum, K.complete]

/-- Kraus operators of the flagged channel: `√q (ι₀ ⊗ |0⟩_C) K₀ᵢ` and `√w (ι₁ ⊗ |1⟩_C) K₁ⱼ`. -/
noncomputable def flagKraus {A' B₀ B₁ : Type} [Fintype A'] [DecidableEq A'] [Fintype B₀]
    [Fintype B₁] [DecidableEq B₀] [DecidableEq B₁] (K₀ : QChannel A' B₀) (K₁ : QChannel A' B₁)
    (q w : ℝ) : K₀.ι ⊕ K₁.ι → Matrix ((B₀ ⊕ B₁) × Fin 2) A' ℂ
  | Sum.inl i => (Real.sqrt q : ℂ) • (flagEmb0 B₀ B₁ * K₀.K i)
  | Sum.inr j => (Real.sqrt w : ℂ) • (flagEmb1 B₀ B₁ * K₁.K j)

lemma flagKraus_complete {A' B₀ B₁ : Type} [Fintype A'] [DecidableEq A'] [Fintype B₀]
    [Fintype B₁] [DecidableEq B₀] [DecidableEq B₁] (K₀ : QChannel A' B₀) (K₁ : QChannel A' B₁)
    (q w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) (hqw : q + w = 1) :
    ∑ s, (flagKraus K₀ K₁ q w s)ᴴ * flagKraus K₀ K₁ q w s = 1 := by
  rw [Fintype.sum_sum_type]
  simp only [flagKraus]
  rw [iso_kraus_sum K₀ _ (flagEmb0_iso B₀ B₁) q hq, iso_kraus_sum K₁ _ (flagEmb1_iso B₀ B₁) w hw,
    ← add_smul, ← Complex.ofReal_add, hqw]
  simp

/-- **The flagged channel** (Eq. (43)) `F(ρ) = q K₀(ρ) ⊗ |0⟩⟨0|_C + w K₁(ρ) ⊗ |1⟩⟨1|_C` for
channels `K₀ : A′ → B(0)`, `K₁ : A′ → B(1)` and `q, w ≥ 0`, `q + w = 1`, with output
`(B(0) ⊕ B(1)) ⊗ C`, `C = ℂ²` (both outputs embedded in `B(0) ⊕ B(1)`). -/
noncomputable def flagged {A' B₀ B₁ : Type} [Fintype A'] [DecidableEq A'] [Fintype B₀]
    [Fintype B₁] [DecidableEq B₀] [DecidableEq B₁] (K₀ : QChannel A' B₀) (K₁ : QChannel A' B₁)
    (q w : ℝ) (hq : 0 ≤ q) (hw : 0 ≤ w) (hqw : q + w = 1) : QChannel A' ((B₀ ⊕ B₁) × Fin 2) where
  ι := K₀.ι ⊕ K₁.ι
  K := flagKraus K₀ K₁ q w
  complete := flagKraus_complete K₀ K₁ q w hq hw hqw

end SharpQCap


