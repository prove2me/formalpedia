-- Prove2me | Definitions.hex_14.hex_1c.Def_QNICNoGo_Experiments
-- name    : QNICNoGo_Experiments
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:44:21.239489+00:00
-- url     : https://prove2.me/theorems/141c4775-51ab-53fb-a663-895830d369b2
-- title:
--   The real and deferring experiments $\mathrm{Exp}_{real}$, $\mathrm{Exp}_{defer}$ and the hybrids of Lemma 4.1
-- statement:
--   For a canonical-form SKQES and an attack channel $\mathcal A:L(C\otimes R)\to L(C\otimes R)$, the following subchannels sample $k\leftarrow\mathrm{Gen}(1^n)$, $r\leftarrow p_k$, and output the ciphertext register, $R$ and the classical key $k$ (Figure 6, p. 13; proof of Lemma 4.1, pp. 18–19). Post-selection keeps the retained outcome without renormalizing.
--
--   1. $\mathrm{Exp}^{\mathcal A}_{real}(\rho_{MR})$: prepare $\mathcal A\circ\mathrm{Enc}_{k;r}(\rho)$; measure $C$ with $\{\Pi_k,1-\Pi_k\}$ and post-select onto $\Pi_k$.
--   2. $\mathrm{Exp}^{\mathcal A}_{defer}(\rho_{M'R})$: prepare $\mathcal A\circ\mathrm{Enc}_{k;r}(\Phi^+_{LM}\otimes\rho)$; measure $LC$ with $\{\tilde\Pi_{k,r},1-\tilde\Pi_{k,r}\}$ and post-select onto $\tilde\Pi_{k,r}$; apply $\mathrm{Enc}_{k;r}$ to $M'$ to get $C'$.
--   3. $\mathrm{Hyb}_1$: as $\mathrm{Exp}_{real}$, then decrypt $C$ with $\mathrm{Dec}_k$ to $M'$ and encrypt $M'$ with $\mathrm{Enc}_{k;r}$ to $C'$.
--   4. $\mathrm{Hyb}_2$: as $\mathrm{Hyb}_1$ with $\Pi_{k,r}$ in place of $\Pi_k$.
--
--   The deferral lemma (Lemma 4.1) states that $\mathrm{Exp}_{real}$ and $\mathrm{Exp}_{defer}$ are negligibly close.
--
--   **Formalization Note** After the post-selection the decrypted state lies in the message block of $M\oplus\bot$; the hybrids re-encrypt that block.
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, p. 13 (Figure 6), pp. 18–19 (proof of Lemma 4.1)

import Definitions.hex_37.hex_03.Def_QNICNoGo_SKQES

set_option autoImplicit false

open scoped Matrix ComplexOrder

/-! # The real and deferring experiments and the hybrids of Lemma 4.1
(Spooner–Tromanhauser, arXiv:2609.38387v1, Figure 6 p. 13; proof of Lemma 4.1, pp. 18–19)

All experiments are subchannels `L(M ⊗ R) → L((C ⊗ R) ⊗ K)` parameterized by an attack
`A : L(C ⊗ R) → L(C ⊗ R)`: they sample `k ← Gen(1^n)` and `r ← p_k`, and output the ciphertext
register, `R` and the classical key `k`. Post-selection keeps the retained outcome without
renormalizing. -/

noncomputable section

namespace QNICNoGo

open Matrix

namespace CanonQES

variable {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]

variable (Q : CanonQES K R M T) (n : ℕ)
variable {r : ℕ → Type} [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]

/-- The output register of the experiments: `(C ⊗ R) ⊗ K` with `K` the classical key register. -/
abbrev ExpOut (K M T : ℕ → Type) (n : ℕ) (ρ : Type) := ((M n × T n) × ρ) × K n

/-- **`Exp^A_real`** (Figure 6, p. 13): sample `k ← Gen(1^n)`, `r ← p_k`; prepare
`A ∘ Enc_{k;r}(ρ_{MR})`; measure `C` with `{Π_k, 1 − Π_k}` and post-select onto `Π_k`; output `C R`
and `k`. -/
def expReal (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (ExpOut K M T n (r n)) :=
  ∑ k, ∑ s, ((Q.gen n k * Q.p n k s : ℝ) : ℂ) •
    (appendR (ketbra k k) ∘ₗ conjL (Matrix.kronecker (Q.projK n k) (1 : Matrix (r n) (r n) ℂ)) ∘ₗ
      A ∘ₗ ampR (Q.encKR n k s) (r n))

/-- Reordering `(L ⊗ M) ⊗ (M′ ⊗ R) ≅ M ⊗ (L ⊗ (M′ ⊗ R))`. -/
def lmEq (l m q : Type) : (l × m) × q ≃ m × (l × q) where
  toFun := fun ⟨⟨x, y⟩, z⟩ => (y, (x, z))
  invFun := fun ⟨y, ⟨x, z⟩⟩ => ((x, y), z)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Reordering `C ⊗ (L ⊗ (M′ ⊗ R)) ≅ (C ⊗ R) ⊗ (L ⊗ M′)`. -/
def deferEq₁ (c l m ρ : Type) : c × (l × (m × ρ)) ≃ (c × ρ) × (l × m) where
  toFun := fun ⟨y, ⟨x, ⟨u, z⟩⟩⟩ => ((y, z), (x, u))
  invFun := fun ⟨⟨y, z⟩, ⟨x, u⟩⟩ => (y, (x, (u, z)))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Reordering `(C ⊗ R) ⊗ (L ⊗ M′) ≅ (L ⊗ C) ⊗ (M′ ⊗ R)`. -/
def deferEq₂ (c l m ρ : Type) : (c × ρ) × (l × m) ≃ (l × c) × (m × ρ) where
  toFun := fun ⟨⟨y, z⟩, ⟨x, u⟩⟩ => ((x, y), (u, z))
  invFun := fun ⟨⟨x, y⟩, ⟨u, z⟩⟩ => ((y, z), (x, u))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- **`Exp^A_defer`** (Figure 6, p. 13), on input `ρ_{M′R}`: sample `k ← Gen(1^n)`, `r ← p_k`;
prepare `A ∘ Enc_{k;r}(Φ⁺_{LM} ⊗ ρ)`; measure `LC` with `{Π̃_{k,r}, 1 − Π̃_{k,r}}` and post-select
onto `Π̃_{k,r}` (the registers `L C` are then discarded); apply `Enc_{k;r}` to `M′` to get `C′`;
output `C′ R` and `k`. -/
def expDefer (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (ExpOut K M T n (r n)) :=
  ∑ k, ∑ s, ((Q.gen n k * Q.p n k s : ℝ) : ℂ) •
    (appendR (ketbra k k) ∘ₗ ampR (Q.encKR n k s) (r n) ∘ₗ ptr1 ∘ₗ
      conjL (Matrix.kronecker (Q.projTilde n k s) (1 : Matrix (M n × r n) (M n × r n) ℂ)) ∘ₗ
      rei (deferEq₂ (M n × T n) (M n) (M n) (r n)) ∘ₗ ampR A (M n × M n) ∘ₗ
      rei (deferEq₁ (M n × T n) (M n) (M n) (r n)) ∘ₗ
      ampR (Q.encKR n k s) (M n × (M n × r n)) ∘ₗ
      rei (lmEq (M n) (M n) (M n × r n)) ∘ₗ prependL (phiPlus (M n)))

/-- **`Hyb₁`** of the proof of Lemma 4.1 (p. 18): sample `k, r`; prepare `A ∘ Enc_{k;r}(ρ_{MR})`;
measure `C` with `{Π_k, 1 − Π_k}` and post-select onto `Π_k`; decrypt `C` with `Dec_k` yielding
`M′`; encrypt `M′` with `Enc_{k;r}` yielding `C′`; output `C′ R` and `k`. (After the
post-selection onto `Π_k` the decrypted state lies in the message block of `M ⊕ ⊥`; `someBlock`
takes that block.) -/
def hybDefer1 (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (ExpOut K M T n (r n)) :=
  ∑ k, ∑ s, ((Q.gen n k * Q.p n k s : ℝ) : ℂ) •
    (appendR (ketbra k k) ∘ₗ ampR (Q.encKR n k s ∘ₗ someBlock (M n) ∘ₗ Q.decK n k) (r n) ∘ₗ
      conjL (Matrix.kronecker (Q.projK n k) (1 : Matrix (r n) (r n) ℂ)) ∘ₗ
      A ∘ₗ ampR (Q.encKR n k s) (r n))

/-- **`Hyb₂`** of the proof of Lemma 4.1 (p. 19): as `Hyb₁` but measuring `C` with
`{Π_{k,r}, 1 − Π_{k,r}}` and post-selecting onto `Π_{k,r}`. -/
def hybDefer2 (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (ExpOut K M T n (r n)) :=
  ∑ k, ∑ s, ((Q.gen n k * Q.p n k s : ℝ) : ℂ) •
    (appendR (ketbra k k) ∘ₗ ampR (Q.encKR n k s ∘ₗ someBlock (M n) ∘ₗ Q.decK n k) (r n) ∘ₗ
      conjL (Matrix.kronecker (Q.projKR n k s) (1 : Matrix (r n) (r n) ℂ)) ∘ₗ
      A ∘ₗ ampR (Q.encKR n k s) (r n))

end CanonQES

end QNICNoGo


