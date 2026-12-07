-- Prove2me | Definitions.hex_37.hex_03.Def_QNICNoGo_SKQES
-- name    : QNICNoGo_SKQES
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:48.757485+00:00
-- url     : https://prove2.me/theorems/3703fc55-29ea-5c34-b14c-307787eb8236
-- title:
--   Symmetric-key quantum encryption in canonical form; QCA and retrospective security
-- statement:
--   **Canonical form** (Definition 2.6 and Lemma 2.2 from [AGM18]). At security parameter $n$ a scheme consists of a key distribution $\mathrm{Gen}(1^n)$ on a finite key set, and for each key $k$ a distribution $p_k$ on encryption randomness, a unitary $U_k$ on $M\otimes T$ (the ciphertext register is $C=M\otimes T$) and orthonormal tags $|\psi(k,r)\rangle_T$. Then
--   $$\mathrm{Enc}_k(\rho)=U_k\Big(\rho\otimes\sum_rp_k(r)|\psi(k,r)\rangle\langle\psi(k,r)|\Big)U_k^\dagger,\qquad \mathrm{Enc}_{k;r}(\rho)=U_k(\rho\otimes|\psi(k,r)\rangle\langle\psi(k,r)|)U_k^\dagger,$$
--   $\Pi_{k,r}=U_k(1_M\otimes|\psi(k,r)\rangle\langle\psi(k,r)|)U_k^\dagger$, $\Pi_k=\sum_r\Pi_{k,r}$, and
--   $$\mathrm{Dec}_k(\varrho)=\mathrm{Tr}_T[U_k^\dagger\Pi_k\varrho\Pi_kU_k]+R_k((1-\Pi_k)\varrho(1-\Pi_k)),\qquad R_k(\varrho)=\mathrm{Tr}[\varrho]\,|\bot\rangle\langle\bot|,$$
--   with output in $L(M\oplus\bot)$; $\mathrm{Dec}_{k;r}$ is the same with $\Pi_{k,r}$. $\tilde\Pi_{k,r}=U_k(|\Phi^+\rangle\langle\Phi^+|_{LM}\otimes|\psi(k,r)\rangle\langle\psi(k,r)|_T)U_k^\dagger$ on $L\otimes C$, $L$ a copy of $M$.
--
--   **Definition 2.7 (QCA security).** For every attack channel $\mathcal A:L(C\otimes R)\to L(C\otimes R)$ (every finite $R$), with
--   $$\Gamma=\mathbb E_k[\mathrm{Dec}_k\circ\mathcal A\circ\mathrm{Enc}_k],\quad \Lambda=1_M\otimes\mathbb E_{k,r}[\Lambda^{acc}_{k,r}]+|\bot\rangle\langle\bot|_M\otimes\Lambda^{rej},\quad \Lambda^{acc}_{k,r}(X_R)=\mathrm{Tr}_{LMT}\big[\tilde\Pi_{k,r}(\mathcal A\circ\mathrm{Enc}_{k;r}(\Phi^+_{LM}\otimes X))\big],$$
--   there is a completely positive $\Lambda^{rej}$ with $\Lambda$ trace preserving and $\|\Gamma-\Lambda\|_\diamond\le\mathrm{negl}(n)$.
--
--   **Definition 4.2 (retrospective security).** With $\mathrm{Reveal}_{k,r}(\rho)=(1-\Pi_\bot)\rho(1-\Pi_\bot)\otimes|k,r\rangle\langle k,r|_K+\Pi_\bot\rho\Pi_\bot\otimes|\bot\rangle\langle\bot|_K$, $\Gamma_R=\mathbb E_{k,r}[\mathrm{Reveal}_{k,r}\circ\mathrm{Dec}_k\circ\mathcal A\circ\mathrm{Enc}_{k;r}]$ and $\Lambda_R=1_M\otimes\mathbb E_{k,r}[|k,r\rangle\langle k,r|_K\otimes\Lambda^{acc}_{k,r}]+|\bot\rangle\langle\bot|_{MK}\otimes\Lambda^{rej}_R$, the same requirement holds for $\Gamma_R,\Lambda_R$.
--
--   Also defined: the acceptance branches $\Gamma^{acc}=(1-\Pi_\bot)\Gamma(\cdot)(1-\Pi_\bot)$, $\hat\Gamma=\mathbb E_{k,r}[\mathrm{Dec}_{k;r}\circ\mathcal A\circ\mathrm{Enc}_{k;r}]$, $\hat\Gamma^{acc}$, $\Gamma_R^{acc}$, $\hat\Gamma_R^{acc}$ (Lemma 4.2, Corollary 4.1).
--
--   **Formalization Note** The canonical form prints $R_k:L(C)\to L(M)$; Fact 2.3, the counterexample verifier (p. 21: "Reject if the outcome is $\Pi_\bot$") and $\Gamma^{rej}$ all use that invalid ciphertexts decrypt to $\bot$, so $R_k$ outputs $\bot$ (this excludes decryptions that output a message on invalid ciphertexts). Security quantifies over families of attacks $\mathcal A_n$ on arbitrary finite registers $R_n$; "$\le\mathrm{negl}(n)$" means a negligible bound that may depend on the attack family.
-- source:
--   Spooner, Tromanhauser, On Removing Interaction from Quantum Proofs, arXiv:2609.38387v1, pp. 10–11 (Definition 2.6, Lemma 2.2, Definition 2.7), pp. 13–14 (Lemma 4.2), p. 16 (Definition 4.2, Corollary 4.1)

import Definitions.hex_1b.hex_fb.Def_QNICNoGo_Linear
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible

set_option autoImplicit false

open scoped Matrix ComplexOrder

/-! # Symmetric-key quantum encryption in canonical form, QCA and retrospective security
(Spooner–Tromanhauser, arXiv:2609.38387v1, Definition 2.6 p. 10, Lemma 2.2 and Definition 2.7
p. 11, Lemma 4.2 p. 13–14, Definition 4.2 and Corollary 4.1 p. 16)

Every scheme is used through its canonical form (Lemma 2.2, from [AGM18] Lemma 1): unitaries
`U_k` on `M ⊗ T` (the ciphertext register is `C = M ⊗ T`), a distribution `p_k` of encryption
randomness and orthonormal tags `|ψ(k,r)⟩_T`. The security parameter is `n`; every register,
key set and randomness set is a family indexed by `n`. -/

noncomputable section

namespace QNICNoGo

open Matrix

/-- **A symmetric-key quantum encryption scheme in canonical form** (Definition 2.6 and
Lemma 2.2, pp. 10–11), at every security parameter `n`: a key distribution `Gen(1^n)` on the
finite key set `K n`, for each key `k` a distribution `p_k` on the randomness set `R n`, a unitary
`U_k` on `M n ⊗ T n` and orthonormal tag vectors `|ψ(k,r)⟩` on `T n` (orthonormal in `r` for each
`k`). The encryption and decryption channels are the derived objects `encK`, `decK` below. -/
structure CanonQES (K R M T : ℕ → Type) [∀ n, Fintype (K n)] [∀ n, Fintype (R n)]
    [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)] [∀ n, Fintype (T n)]
    [∀ n, DecidableEq (T n)] where
  /-- `Pr[Gen(1^n) = k]`. -/
  gen : ∀ n, K n → ℝ
  gen_nonneg : ∀ n k, 0 ≤ gen n k
  gen_sum : ∀ n, ∑ k, gen n k = 1
  /-- `p_k(r)`. -/
  p : ∀ n, K n → R n → ℝ
  p_nonneg : ∀ n k r, 0 ≤ p n k r
  p_sum : ∀ n k, ∑ r, p n k r = 1
  /-- `U_k`. -/
  U : ∀ n, K n → Matrix (M n × T n) (M n × T n) ℂ
  U_unitary : ∀ n k, U n k ∈ Matrix.unitaryGroup (M n × T n) ℂ
  /-- `|ψ(k,r)⟩_T`. -/
  ψ : ∀ n, K n → R n → T n → ℂ
  ψ_orthonormal : ∀ n k r r', star (ψ n k r) ⬝ᵥ ψ n k r' = if r = r' then 1 else 0

namespace CanonQES

variable {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]

variable (Q : CanonQES K R M T) (n : ℕ)

/-- The tag state `∑_r p_k(r) |ψ(k,r)⟩⟨ψ(k,r)|`. -/
def tagState (k : K n) : Matrix (T n) (T n) ℂ :=
  ∑ r, ((Q.p n k r : ℝ) : ℂ) • proj (Q.ψ n k r)

/-- `Enc_k(ρ_M) = U_k (ρ ⊗ ∑_r p_k(r)|ψ(k,r)⟩⟨ψ(k,r)|) U_k†` (Lemma 2.2, p. 11). -/
def encK (k : K n) : LMap (M n) (M n × T n) :=
  conjL (Q.U n k) ∘ₗ appendR (Q.tagState n k)

/-- `Enc_{k;r}(ρ_M) = U_k (ρ ⊗ |ψ(k,r)⟩⟨ψ(k,r)|) U_k†` (p. 11). -/
def encKR (k : K n) (r : R n) : LMap (M n) (M n × T n) :=
  conjL (Q.U n k) ∘ₗ appendR (proj (Q.ψ n k r))

/-- `Π_{k,r} = U_k (1_M ⊗ |ψ(k,r)⟩⟨ψ(k,r)|) U_k†`, the projector onto valid ciphertexts under
key `k` and randomness `r` (p. 11). -/
def projKR (k : K n) (r : R n) : Matrix (M n × T n) (M n × T n) ℂ :=
  Q.U n k * Matrix.kronecker (1 : Matrix (M n) (M n) ℂ) (proj (Q.ψ n k r)) * (Q.U n k)ᴴ

/-- `Π_k = ∑_r Π_{k,r}`, the projector onto valid ciphertexts under key `k` (p. 11). -/
def projK (k : K n) : Matrix (M n × T n) (M n × T n) ℂ :=
  ∑ r, Q.projKR n k r

/-- The rejection symbol: the operator `|⊥⟩⟨⊥|` on `M ⊕ ⊥` (`none` is `⊥`). -/
def botProj (m : Type) [DecidableEq m] : Matrix (Option m) (Option m) ℂ := Matrix.single none none 1

/-- The embedding `L(M) → L(M ⊕ ⊥)` of operators on the message space. -/
def embSome (m : Type) : LMap m (Option m) :=
  matOfLin fun i j =>
    match i, j with
    | some x, some y => entryL x y
    | _, _ => 0

/-- The compression `L(M ⊕ ⊥) → L(M)` onto the message block. -/
def someBlock (m : Type) : LMap (Option m) m :=
  matOfLin fun x y => entryL (some x) (some y)

/-- The rejection map `R_k(ϱ) = Tr[ϱ] |⊥⟩⟨⊥|`: invalid ciphertexts decrypt to `⊥`. -/
def rejMap (c m : Type) [Fintype c] : LMap c (Option m) :=
  matOfLin fun i j =>
    match i, j with
    | none, none => ∑ k : c, entryL k k
    | _, _ => 0

/-- `Dec_k(ϱ_C) = Tr_T[U_k† Π_k ϱ Π_k U_k] + R_k((1 − Π_k) ϱ (1 − Π_k))` (Lemma 2.2, p. 11), with
output on `M ⊕ ⊥` and the rejection map `R_k` outputting `⊥` (see `rejMap`). -/
def decK (k : K n) : LMap (M n × T n) (Option (M n)) :=
  embSome (M n) ∘ₗ ptr2 ∘ₗ conjL (Q.U n k)ᴴ ∘ₗ conjL (Q.projK n k) +
    rejMap (M n × T n) (M n) ∘ₗ conjL (1 - Q.projK n k)

/-- `Dec_{k;r}(ϱ_C) = Tr_T[U_k† Π_{k,r} ϱ Π_{k,r} U_k] + R_k((1 − Π_{k,r}) ϱ (1 − Π_{k,r}))`
(p. 11): decryption that accepts only ciphertexts encrypted with randomness `r`. -/
def decKR (k : K n) (r : R n) : LMap (M n × T n) (Option (M n)) :=
  embSome (M n) ∘ₗ ptr2 ∘ₗ conjL (Q.U n k)ᴴ ∘ₗ conjL (Q.projKR n k r) +
    rejMap (M n × T n) (M n) ∘ₗ conjL (1 - Q.projKR n k r)

/-- Reordering `(L ⊗ M) ⊗ T ≅ L ⊗ (M ⊗ T)`. -/
def assocEq (l m t : Type) : (l × m) × t ≃ l × (m × t) := Equiv.prodAssoc l m t

/-- `Π̃_{k,r} = U_k (|Φ⁺⟩⟨Φ⁺|_{LM} ⊗ |ψ(k,r)⟩⟨ψ(k,r)|_T) U_k†` on `L ⊗ C`, `L` a copy of `M`
(Definition 2.7, p. 11): the projector onto valid ciphertexts with randomness `r` encrypting half
of `|Φ⁺⟩`. -/
def projTilde (k : K n) (r : R n) : Matrix (M n × (M n × T n)) (M n × (M n × T n)) ℂ :=
  Matrix.kronecker (1 : Matrix (M n) (M n) ℂ) (Q.U n k) *
    Matrix.reindex (assocEq (M n) (M n) (T n)) (assocEq (M n) (M n) (T n))
      (Matrix.kronecker (phiPlus (M n)) (proj (Q.ψ n k r))) *
    (Matrix.kronecker (1 : Matrix (M n) (M n) ℂ) (Q.U n k))ᴴ

/-- `Π_⊥ ⊗ 1` and `(1 − Π_⊥) ⊗ 1` on `(M ⊕ ⊥) ⊗ R`. -/
def botProjR (m ρ : Type) [DecidableEq m] [DecidableEq ρ] :
    Matrix (Option m × ρ) (Option m × ρ) ℂ :=
  Matrix.kronecker (botProj m) 1

variable {r : ℕ → Type} [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]

/-- The real effective attack map `Γ = E_k[Dec_k ∘ A ∘ Enc_k]` (Definition 2.7, p. 11) for an attack
`A : L(C ⊗ R) → L(C ⊗ R)`, as a map `L(M ⊗ R) → L((M ⊕ ⊥) ⊗ R)`. -/
def Gamma (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) : LMap (M n × r n) (Option (M n) × r n) :=
  ∑ k, ((Q.gen n k : ℝ) : ℂ) • (ampR (Q.decK n k) (r n) ∘ₗ A ∘ₗ ampR (Q.encK n k) (r n))

/-- The acceptance branch `Γ^acc = (1 − Π_⊥) Γ(·) (1 − Π_⊥)` (Lemma 4.2, p. 13; proof of Lemma 4.4,
p. 17). -/
def GammaAcc (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (Option (M n) × r n) :=
  conjL (1 - botProjR (M n) (r n)) ∘ₗ Q.Gamma n A

/-- The modified attack map `Γ̂ = E_{k,r}[Dec_{k;r} ∘ A ∘ Enc_{k;r}]` (Lemma 4.2, pp. 13–14). -/
def GammaHat (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (Option (M n) × r n) :=
  ∑ k, ∑ s, ((Q.gen n k * Q.p n k s : ℝ) : ℂ) •
    (ampR (Q.decKR n k s) (r n) ∘ₗ A ∘ₗ ampR (Q.encKR n k s) (r n))

/-- The acceptance branch `Γ̂^acc` of `Γ̂`. -/
def GammaHatAcc (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (Option (M n) × r n) :=
  conjL (1 - botProjR (M n) (r n)) ∘ₗ Q.GammaHat n A

/-- Reordering `(L ⊗ M) ⊗ R ≅ M ⊗ (L ⊗ R)`. -/
def lmrEq (l m ρ : Type) : (l × m) × ρ ≃ m × (l × ρ) where
  toFun := fun ⟨⟨x, y⟩, z⟩ => (y, (x, z))
  invFun := fun ⟨y, ⟨x, z⟩⟩ => ((x, y), z)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Reordering `C ⊗ (L ⊗ R) ≅ (C ⊗ R) ⊗ L`. -/
def clrEq (c l ρ : Type) : c × (l × ρ) ≃ (c × ρ) × l where
  toFun := fun ⟨y, ⟨x, z⟩⟩ => ((y, z), x)
  invFun := fun ⟨⟨y, z⟩, x⟩ => (y, (x, z))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Reordering `(C ⊗ R) ⊗ L ≅ (L ⊗ C) ⊗ R`. -/
def crlEq (c l ρ : Type) : (c × ρ) × l ≃ (l × c) × ρ where
  toFun := fun ⟨⟨y, z⟩, x⟩ => ((x, y), z)
  invFun := fun ⟨⟨x, y⟩, z⟩ => ((y, z), x)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- `A ∘ Enc_{k;r}(Φ⁺_{LM} ⊗ X_R)` as an operator on `(L ⊗ C) ⊗ R`. -/
def attackOnPhi (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) (k : K n) (s : R n) :
    LMap (r n) ((M n × (M n × T n)) × r n) :=
  rei (crlEq (M n × T n) (M n) (r n)) ∘ₗ ampR A (M n) ∘ₗ
    rei (clrEq (M n × T n) (M n) (r n)) ∘ₗ ampR (Q.encKR n k s) (M n × r n) ∘ₗ
    rei (lmrEq (M n) (M n) (r n)) ∘ₗ prependL (phiPlus (M n))

/-- `Λ^acc_{k,r}(X_R) = Tr_{LMT}[Π̃_{k,r} (A ∘ Enc_{k;r}(Φ⁺_{LM} ⊗ X))]` (Definition 2.7, p. 11). -/
def LambdaAccKR (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) (k : K n) (s : R n) :
    LMap (r n) (r n) :=
  ptr1 ∘ₗ mulLeftL (Matrix.kronecker (Q.projTilde n k s) (1 : Matrix (r n) (r n) ℂ)) ∘ₗ
    Q.attackOnPhi n A k s

/-- `E_{k,r}[Λ^acc_{k,r}]`. -/
def LambdaAccAvg (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) : LMap (r n) (r n) :=
  ∑ k, ∑ s, ((Q.gen n k * Q.p n k s : ℝ) : ℂ) • Q.LambdaAccKR n A k s

/-- The rejection part `|⊥⟩⟨⊥|_M ⊗ Λ^rej`, which discards the message: `X_{MR} ↦ |⊥⟩⟨⊥| ⊗
Λ^rej(Tr_M X)`. -/
def rejPart (Λrej : LMap (r n) (r n)) : LMap (M n × r n) (Option (M n) × r n) :=
  prependL (botProj (M n)) ∘ₗ Λrej ∘ₗ ptr1

/-- The simulated effective attack map `Λ = 1_M ⊗ E_{k,r}[Λ^acc_{k,r}] + |⊥⟩⟨⊥|_M ⊗ Λ^rej`
(Definition 2.7, p. 11). -/
def Lambda (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) (Λrej : LMap (r n) (r n)) :
    LMap (M n × r n) (Option (M n) × r n) :=
  ampR (embSome (M n)) (r n) ∘ₗ ampL (M n) (Q.LambdaAccAvg n A) + rejPart n Λrej

end CanonQES

open CanonQES

variable {K R M T : ℕ → Type} [∀ n, Fintype (K n)] [∀ n, DecidableEq (K n)]
  [∀ n, Fintype (R n)] [∀ n, DecidableEq (R n)] [∀ n, Fintype (M n)] [∀ n, DecidableEq (M n)]
  [∀ n, Fintype (T n)] [∀ n, DecidableEq (T n)]

/-- **Definition 2.7** (QCA security, p. 11). For every family of registers `R` and every family
of attack channels `A_n : L(C ⊗ R) → L(C ⊗ R)`, there is a family of completely positive maps
`Λ^rej_n : L(R) → L(R)` such that every simulated map `Λ_n` is trace preserving and
`‖Γ_n − Λ_n‖⋄ ≤ negl(n)`. -/
def QCASecure (Q : CanonQES K R M T) : Prop :=
  ∀ (r : ℕ → Type) [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]
    (A : ∀ n, LMap ((M n × T n) × r n) ((M n × T n) × r n)),
    (∀ n, IsChannel (A n)) →
    ∃ Λrej : ∀ n, LMap (r n) (r n),
      (∀ n, IsCP (Λrej n)) ∧ (∀ n, IsTP (Q.Lambda n (A n) (Λrej n))) ∧
      ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
        ∀ n, dnorm (Q.Gamma n (A n) - Q.Lambda n (A n) (Λrej n)) ≤ ν n

namespace CanonQES

variable (Q : CanonQES K R M T) (n : ℕ)
variable {r : ℕ → Type} [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]

/-- The classical register `K` of Definition 4.2: a pair `(k, r)` or the symbol `⊥` (`none`). -/
abbrev KReg (K R : ℕ → Type) (n : ℕ) := Option (K n × R n)

/-- `Reveal_{k,r}(ρ) = (1 − Π_⊥)ρ(1 − Π_⊥) ⊗ |k,r⟩⟨k,r|_K + Π_⊥ ρ Π_⊥ ⊗ |⊥⟩⟨⊥|_K`
(Definition 4.2, p. 16), a channel `L(M ⊕ ⊥) → L((M ⊕ ⊥) ⊗ K)`. -/
def reveal (k : K n) (s : R n) : LMap (Option (M n)) (Option (M n) × KReg K R n) :=
  appendR (ketbra (some (k, s)) (some (k, s))) ∘ₗ conjL (1 - botProj (M n)) +
    appendR (ketbra none none) ∘ₗ conjL (botProj (M n))

/-- Reordering `(X ⊗ K) ⊗ R`: `(M ⊕ ⊥) ⊗ K ⊗ R`, the output register of the retrospective maps. -/
abbrev RetOut (M K R : ℕ → Type) (n : ℕ) (ρ : Type) := (Option (M n) × KReg K R n) × ρ

/-- `Γ_R = E_{k,r}[Reveal_{k,r} ∘ Dec_k ∘ A ∘ Enc_{k;r}]` (Definition 4.2, p. 16). -/
def GammaR (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (RetOut M K R n (r n)) :=
  ∑ k, ∑ s, ((Q.gen n k * Q.p n k s : ℝ) : ℂ) •
    (ampR (reveal (M := M) n k s ∘ₗ Q.decK n k) (r n) ∘ₗ A ∘ₗ ampR (Q.encKR n k s) (r n))

/-- `Γ̂_R = E_{k,r}[Reveal_{k,r} ∘ Dec_{k;r} ∘ A ∘ Enc_{k;r}]` (Corollary 4.1, p. 16). -/
def GammaHatR (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (RetOut M K R n (r n)) :=
  ∑ k, ∑ s, ((Q.gen n k * Q.p n k s : ℝ) : ℂ) •
    (ampR (reveal (M := M) n k s ∘ₗ Q.decKR n k s) (r n) ∘ₗ A ∘ₗ ampR (Q.encKR n k s) (r n))

/-- The projector `(1 − Π_⊥) ⊗ 1_K ⊗ 1_R` on the output of the retrospective maps. -/
def accProjR (ρ : Type) [Fintype ρ] [DecidableEq ρ] : Matrix (RetOut M K R n ρ) (RetOut M K R n ρ) ℂ :=
  Matrix.kronecker (Matrix.kronecker (1 - botProj (M n)) (1 : Matrix (KReg K R n) (KReg K R n) ℂ)) 1

/-- The acceptance branch `Γ_R^acc = (1 − Π_⊥) Γ_R(·) (1 − Π_⊥)` (Corollary 4.1, p. 16). -/
def GammaRAcc (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (RetOut M K R n (r n)) :=
  conjL (accProjR (M := M) (K := K) (R := R) n (r n)) ∘ₗ Q.GammaR n A

/-- The acceptance branch `Γ̂_R^acc` (Corollary 4.1, p. 16). -/
def GammaHatRAcc (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (RetOut M K R n (r n)) :=
  conjL (accProjR (M := M) (K := K) (R := R) n (r n)) ∘ₗ Q.GammaHatR n A

/-- The isometry `|m, s⟩ ↦ |some m, some (k,r)⟩|s⟩` attaching the revealed key and randomness. -/
def attachKR (ρ : Type) [DecidableEq ρ] (k : K n) (s : R n) :
    Matrix (RetOut M K R n ρ) (M n × ρ) ℂ :=
  Matrix.of fun i j => if i.1.1 = some j.1 ∧ i.1.2 = some (k, s) ∧ i.2 = j.2 then 1 else 0

/-- The acceptance part of `Λ_R`: `1_M ⊗ E_{k,r}[|k,r⟩⟨k,r|_K ⊗ Λ^acc_{k,r}]`
(Definition 4.2, p. 16). -/
def LambdaRAcc (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) :
    LMap (M n × r n) (RetOut M K R n (r n)) :=
  ∑ k, ∑ s, ((Q.gen n k * Q.p n k s : ℝ) : ℂ) •
    (conjL (attachKR (M := M) n (r n) k s) ∘ₗ ampL (M n) (Q.LambdaAccKR n A k s))

/-- `|⊥⟩⟨⊥|_{MK} ⊗ Λ^rej_R`: discard the message, output `⊥` on `M` and `K`. -/
def rejPartR (Λrej : LMap (r n) (r n)) : LMap (M n × r n) (RetOut M K R n (r n)) :=
  prependL (ketbra ((none : Option (M n)), (none : KReg K R n)) (none, none)) ∘ₗ Λrej ∘ₗ ptr1

/-- The simulated retrospective map `Λ_R = 1_M ⊗ E_{k,r}[|k,r⟩⟨k,r|_K ⊗ Λ^acc_{k,r}] +
|⊥⟩⟨⊥|_{MK} ⊗ Λ^rej_R` (Definition 4.2, p. 16). -/
def LambdaR (A : LMap ((M n × T n) × r n) ((M n × T n) × r n)) (Λrej : LMap (r n) (r n)) :
    LMap (M n × r n) (RetOut M K R n (r n)) :=
  Q.LambdaRAcc n A + rejPartR (K := K) (R := R) n Λrej

end CanonQES

/-- **Definition 4.2** (QCA with retrospective security, p. 16). For every family of registers
`R` and attack channels `A_n : L(C ⊗ R) → L(C ⊗ R)` there is a family of completely positive maps
`Λ^rej_{R,n}` such that every `Λ_{R,n}` is trace preserving and `‖Γ_{R,n} − Λ_{R,n}‖⋄ ≤ negl(n)`. -/
def RetroSecure (Q : CanonQES K R M T) : Prop :=
  ∀ (r : ℕ → Type) [∀ n, Fintype (r n)] [∀ n, DecidableEq (r n)]
    (A : ∀ n, LMap ((M n × T n) × r n) ((M n × T n) × r n)),
    (∀ n, IsChannel (A n)) →
    ∃ Λrej : ∀ n, LMap (r n) (r n),
      (∀ n, IsCP (Λrej n)) ∧ (∀ n, IsTP (Q.LambdaR n (A n) (Λrej n))) ∧
      ∃ ν : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible ν ∧
        ∀ n, dnorm (Q.GammaR n (A n) - Q.LambdaR n (A n) (Λrej n)) ≤ ν n

end QNICNoGo


