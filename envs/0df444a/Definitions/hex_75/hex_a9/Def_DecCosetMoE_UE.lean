-- Prove2me | Definitions.hex_75.hex_a9.Def_DecCosetMoE_UE
-- name    : DecCosetMoE_UE
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:58.261634+00:00
-- url     : https://prove2.me/theorems/75a9989a-629b-5f24-9e19-34807b956a11
-- title:
--   Unclonable bit encryption, the unclonable-indistinguishable experiment, Coset-UE, Lemma 11 schemes, Decisional-Coset-MOE and its variants (Definitions 9, 10, 38; Remark 4; Corollary 3)
-- statement:
--   An unclonable bit-encryption scheme (Definition 9) at one security parameter: a key distribution on a finite key set, ciphertext states $\rho^{k,m}_{ct}$, decryption POVMs. An adversary is a channel $\Phi_A$ to $\mathbb C^{d_B}\otimes\mathbb C^{d_C}$ ($d_B,d_C$ arbitrary) and binary POVMs $\{B^k_m\}$, $\{C^k_m\}$ for every key. The UI experiment samples $k$, a uniform bit $m$, splits $\rho^{k,m}_{ct}$, reveals $k$; win iff both output $m$: $\Pr=\sum_k p_k\frac12\sum_m\mathrm{Tr}[(B^k_m\otimes C^k_m)\Phi_A(\rho^{k,m}_{ct})]$. $\epsilon$-UI security (Definition 10): $\Pr\le\frac12+\epsilon$ for every adversary.
--
--   Lemma 11 schemes: Hermitian $\Theta_k$ on $(\mathbb C^2)^{\otimes\ell}$ with $\mathrm{tr}\Theta_k=0$, $\Theta_k^2=I$, $\mathrm{tr}[\Theta_k\Theta_{k'}]=2^\ell\delta_{kk'}$; $\mathrm{Enc}(k,m)=(I+(-1)^m\Theta_k)/2^\ell$, $\mathrm{Dec}=((I\pm\Theta_k)/2)$; $\mathrm{Col}(P)=\sum_kp_k^2$.
--
--   Coset-UE (Lemma 10): keys $(u,v)$ uniform among nonzero orthogonal pairs in $\mathbb F_2^{2n}$; the ciphertext is the average over $A\in\mathrm{Compatible}(u,v)$ (dimension $n$, $u\in A$, $v\in A^\perp$) and over $(s,t)$ with $\langle u,t\rangle+\langle v,s\rangle=m$ of $|A_{s,t}\rangle\langle A_{s,t}|$; Dec measures $\langle v,x\rangle$, applies $H^{\otimes2n}$, measures $\langle u,x\rangle$ and outputs the sum.
--
--   Decisional-Coset-MOE (Definition 38): uniform $n$-dimensional $A\le\mathbb F_2^{2n}$, uniform $s,t$; $A$ applies $\Phi_A$ to $|A_{s,t}\rangle$; then uniform $u\in A\setminus\{0\}$, $v\in A^\perp\setminus\{0\}$ to both; binary POVMs indexed by $(u,v)$; win iff $b_B=b_C=\langle u,t\rangle+\langle v,s\rangle$. Remark 4's variant lets the POVMs depend on $A$; Corollary 3's variant gives $B$ and $C$ the correlated outputs $(z_B,z_C)$ of an arbitrary probability distribution $\mathrm{Post}(A,u,v)$ (any types, countable support). $\epsilon_{DCMOE,n}=\frac12\sqrt{2^{2n}/((2^{2n}-1)(2^{2n-1}-1))}$.
--
--   **Formalization Note** The receivers' POVMs are indexed by everything they receive. Uniform averages over empty sets are $0$ (only at $n=0$, excluded by the theorems).
-- source:
--   Behera, Çakan, Goyal, Decisional Monogamy-of-Entanglement for Coset States and Applications to Unclonable Cryptography with Correlated Challenges, arXiv:2608.18841v2, Definitions 9–10 pp. 26–27, Definition 38 and Lemma 10 p. 62, Lemma 11 and Remark 4 p. 63, pp. 64–65, Corollary 3 p. 72

import Mathlib
import Definitions.hex_2f.hex_54.Def_DecCosetMoE_Quantum

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace DecCosetMoE

open QAlgorithms

/-! # Unclonable bit encryption, the unclonable-indistinguishable experiment, Coset-UE, the
operator-family schemes of Lemma 11 and the Decisional-Coset-MOE experiment

arXiv:2608.18841v2, Definitions 9–10 (pp. 26–27), Definition 38 and Lemma 10 (p. 62),
Remark 4 and Lemma 11 (p. 63), proof of Theorem 20 (pp. 64–65), Corollary 3 (p. 72).

Everything here is information-theoretic: adversaries are arbitrary finite-dimensional channels
and binary POVMs (Definition 9, p. 26; §7, p. 62: "all adversaries in this section are
computationally unbounded and can be modeled as arbitrary (finite-dimensional) quantum
channels"). The security parameter only fixes `n`; every object is stated for one fixed value. -/

/-- **An unclonable encryption scheme for bits** (Definition 9, p. 26), for one value of the
security parameter: the distribution `key` of `KeyGen(1^λ)` on a finite key space `K`, the
ciphertext state `enc k m` of `Enc(k, m)` on the finite-dimensional space indexed by `ι`, and the
decryption POVM `dec k` of `Dec(k, ·)` (outcome = the decrypted bit). -/
structure UEScheme (K : Type) [Fintype K] (ι : Type) [Fintype ι] [DecidableEq ι] where
  /-- `Pr[KeyGen(1^λ) = k]`. -/
  key : K → ℝ
  /-- The ciphertext state `ρ_ct ← Enc(k, m)`. -/
  enc : K → ZMod 2 → Matrix ι ι ℂ
  /-- The POVM `{dec k 0, dec k 1}` measured by `Dec(k, ·)`. -/
  dec : K → ZMod 2 → Matrix ι ι ℂ

/-- **An adversary `A_UE = (A, B, C)` in the unclonable-indistinguishable experiment**
(Definition 9, eq. (11), p. 26): a map `Φ_A : L(H_ct) → L(H_B ⊗ H_C)` for arbitrary
finite-dimensional `H_B = ℂ^{dB}`, `H_C = ℂ^{dC}`, and for every key `k` binary POVMs `{B^k_m}` on
`H_B` and `{C^k_m}` on `H_C`. Validity (`Valid`) requires `Φ_A` to be a channel. -/
structure UEAdv (K : Type) (ι : Type) where
  /-- `dim H_B`. -/
  dB : ℕ
  /-- `dim H_C`. -/
  dC : ℕ
  /-- The splitting map `Φ_A`. -/
  Φ : Superop ι (Fin dB × Fin dC)
  /-- `B`'s POVM after receiving the key `k`. -/
  B : K → ZMod 2 → Matrix (Fin dB) (Fin dB) ℂ
  /-- `C`'s POVM after receiving the key `k`. -/
  C : K → ZMod 2 → Matrix (Fin dC) (Fin dC) ℂ

/-- The adversary is admissible: `Φ_A` is a quantum channel and every `B^k`, `C^k` is a binary
POVM. -/
def UEAdv.Valid {K ι : Type} [Fintype ι] [DecidableEq ι] (A : UEAdv K ι) : Prop :=
  IsChannel A.Φ ∧ (∀ k, IsBinPOVM (A.B k)) ∧ ∀ k, IsBinPOVM (A.C k)

/-- **`Pr[UE-Unclonable-Indistinguishable_{UE, A_UE}(1^λ) = 1]`** (Definition 9, steps 1–5,
pp. 26–27): `k ← KeyGen`, `m ← {0,1}` uniform, `ρ_ct ← Enc(k, m)`, `A` applies `Φ_A`, `k` is
revealed to `B` and `C`, who measure `{B^k}`, `{C^k}`; the output is `1` iff both outcomes equal
`m`. -/
def uiWin {K ι : Type} [Fintype K] [Fintype ι] [DecidableEq ι] (S : UEScheme K ι)
    (A : UEAdv K ι) : ℝ :=
  ∑ k, S.key k * ∑ m : ZMod 2, (1 / 2 : ℝ) * reTr ((A.B k m ⊗ₖ A.C k m) * A.Φ (S.enc k m))

/-- **`ϵ`-unclonable indistinguishable security** (Definition 10, eqs. (13)–(14), p. 27): every
(computationally unbounded) adversary wins with probability at most `1/2 + ϵ`. -/
def UISecure {K ι : Type} [Fintype K] [Fintype ι] [DecidableEq ι] (S : UEScheme K ι) (ε : ℝ) :
    Prop :=
  ∀ A : UEAdv K ι, A.Valid → uiWin S A ≤ 1 / 2 + ε

/-! ### Lemma 11: schemes from operator families -/

/-- The three hypotheses of Lemma 11 (p. 63) on a family `{Θ_k}_{k ∈ K}` of operators on
`(ℂ²)^{⊗ℓ}`: each `Θ_k` is Hermitian, `tr Θ_k = 0`, `Θ_k² = I`, and
`tr[Θ_k Θ_{k'}] = N δ_{k,k'}` with `N = 2^ℓ`. -/
def IsPauliLikeFamily {ℓ : ℕ} {K : Type} [DecidableEq K] (Θ : K → Matrix (F2V ℓ) (F2V ℓ) ℂ) :
    Prop :=
  (∀ k, (Θ k).IsHermitian) ∧ (∀ k, (Θ k).trace = 0) ∧ (∀ k, Θ k * Θ k = 1) ∧
    ∀ k k', (Θ k * Θ k').trace = if k = k' then (2 : ℂ) ^ ℓ else 0

/-- **The scheme of Lemma 11** (p. 63–64): `GenKey` samples `k ← P = {p_k}`;
`Enc(k, m) = (1/N)(I + (−1)^m Θ_k)` with `N = 2^ℓ`; `Dec(k, ·)` measures the POVM
`((I + Θ_k)/2, (I − Θ_k)/2)`. -/
def opFamilyScheme {ℓ : ℕ} {K : Type} [Fintype K] (Θ : K → Matrix (F2V ℓ) (F2V ℓ) ℂ)
    (p : K → ℝ) : UEScheme K (F2V ℓ) where
  key := p
  enc k m := ((2 : ℂ) ^ ℓ)⁻¹ • (1 + sgn m • Θ k)
  dec k m := (1 / 2 : ℂ) • (1 + sgn m • Θ k)

/-- The collision probability `Col(P) = Σ_k p_k²` (Lemma 11, p. 64). -/
def colP {K : Type} [Fintype K] (p : K → ℝ) : ℝ := ∑ k, p k ^ 2

/-! ### Coset-UE (Lemma 10) -/

/-- The key space of Coset-UE, `K = {(u, v) : u, v ∈ 𝔽₂^{2n} ∖ {0}, ⟨u, v⟩ = 0}` (p. 62, p. 63). -/
def CosetKey (n : ℕ) : Type :=
  {k : F2V (2 * n) × F2V (2 * n) // k.1 ≠ 0 ∧ k.2 ≠ 0 ∧ ip k.1 k.2 = 0}

noncomputable instance (n : ℕ) : Fintype (CosetKey n) := by
  unfold CosetKey; classical exact inferInstance

noncomputable instance (n : ℕ) : DecidableEq (CosetKey n) := by
  unfold CosetKey; classical exact inferInstance

open Classical in
/-- `Compatible(u, v)`: the `n`-dimensional subspaces `A ≤ 𝔽₂^{2n}` with `u ∈ A` and `v ∈ A^⊥`
(p. 63, p. 65). -/
def compatible (n : ℕ) (u v : F2V (2 * n)) : Finset (Finset (F2V (2 * n))) :=
  (subspacesDim (2 * n) n).filter fun A => u ∈ A ∧ v ∈ perpF A

open Classical in
/-- The Coset-UE ciphertext conditioned on the subspace `A` (eq. (72), p. 65): the uniform
mixture of `|A_{s,t}⟩⟨A_{s,t}|` over the shifts `(s, t)` with `⟨u, t⟩ + ⟨v, s⟩ = m`. -/
def cosetCipherGiven (n : ℕ) (u v : F2V (2 * n)) (m : ZMod 2) (A : Finset (F2V (2 * n))) :
    Matrix (F2V (2 * n)) (F2V (2 * n)) ℂ :=
  mavg (Finset.univ.filter fun st : F2V (2 * n) × F2V (2 * n) => ip u st.2 + ip v st.1 = m)
    fun st => cosetState A st.1 st.2

/-- **Coset-UE** (Lemma 10, p. 62): `GenKey` samples `(u, v)` uniformly from the key space;
`Enc((u, v), m)` samples a uniform `A ∈ Compatible(u, v)` and uniform `(s, t)` with
`m = ⟨u, t⟩ + ⟨v, s⟩` and outputs `|A_{s,t}⟩` (the ciphertext is the resulting mixed state);
`Dec((u, v), ·)` measures `m₁ = ⟨v, x⟩` in the computational basis, applies `H^{⊗2n}`, measures
`m₂ = ⟨u, x⟩`, and outputs `m₁ + m₂`, i.e. the POVM
`E_m = Σ_{m₁+m₂=m} P^v_{m₁} H P^u_{m₂} H P^v_{m₁}` with `P^w_b` the parity projectors. -/
def cosetUE (n : ℕ) : UEScheme (CosetKey n) (F2V (2 * n)) where
  key _ := 1 / (Fintype.card (CosetKey n) : ℝ)
  enc k m := mavg (compatible n k.1.1 k.1.2) (cosetCipherGiven n k.1.1 k.1.2 m)
  dec k m := ∑ m₁ : ZMod 2, parityProj k.1.2 m₁ * hadamardN (2 * n) *
    parityProj k.1.1 (m - m₁) * hadamardN (2 * n) * parityProj k.1.2 m₁

/-! ### Decisional-Coset-MOE (Definition 38) and its variants -/

/-- **A triplet of (unbounded) adversaries for Decisional-Coset-MOE in the form of Remark 4**:
the channel `Φ_A` applied by `A` to the `2n`-qubit coset state, with output registers
`R1 = ℂ^{dB}` (to `B`) and `R2 = ℂ^{dC}` (to `C`), and binary POVMs of `B` and `C` that depend on
everything they receive: the subspace `A` (revealed in Remark 4) and the pair `(u, v)`. -/
structure MoEAdvA (n : ℕ) where
  /-- `dim R1`. -/
  dB : ℕ
  /-- `dim R2`. -/
  dC : ℕ
  /-- `A`'s splitting channel. -/
  Φ : Superop (F2V (2 * n)) (Fin dB × Fin dC)
  /-- `B`'s POVM on input `(A, u, v)`. -/
  B : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → ZMod 2 → Matrix (Fin dB) (Fin dB) ℂ
  /-- `C`'s POVM on input `(A, u, v)`. -/
  C : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → ZMod 2 → Matrix (Fin dC) (Fin dC) ℂ

/-- Admissibility: `Φ_A` is a channel and all POVMs are binary POVMs. -/
def MoEAdvA.Valid {n : ℕ} (A : MoEAdvA n) : Prop :=
  IsChannel A.Φ ∧ (∀ S u v, IsBinPOVM (A.B S u v)) ∧ ∀ S u v, IsBinPOVM (A.C S u v)

/-- **`Pr[Decisional-Coset-MOE = 1]` with `A` revealed to `B` and `C`** (Definition 38, p. 62,
with the modification of Remark 4, p. 63): a uniform `n`-dimensional `A ≤ 𝔽₂^{2n}`, uniform
`s, t ∈ 𝔽₂^{2n}`, `|A_{s,t}⟩` sent to `A`, `u ← A ∖ {0}`, `v ← A^⊥ ∖ {0}` uniform after the split;
win iff `b_B = b_C = ⟨u, t⟩ + ⟨v, s⟩`. -/
def dcmoeWinA {n : ℕ} (Adv : MoEAdvA n) : ℝ :=
  avg (subspacesDim (2 * n) n) fun A => avg Finset.univ fun s => avg Finset.univ fun t =>
    avg (A.erase 0) fun u => avg ((perpF A).erase 0) fun v =>
      reTr ((Adv.B A u v (ip u t + ip v s) ⊗ₖ Adv.C A u v (ip u t + ip v s)) *
        Adv.Φ (cosetState A s t))

/-- **A triplet of adversaries `A_moe = (A, B, C)` for Decisional-Coset-MOE** (Definition 38,
p. 62): `A`'s channel `Φ_A` from the `2n` qubits of the coset state to `R1 ⊗ R2` (arbitrary finite
dimensions) and binary POVMs of `B` and `C` indexed by the pair `(u, v)` they receive. -/
structure MoEAdv (n : ℕ) where
  /-- `dim R1`. -/
  dB : ℕ
  /-- `dim R2`. -/
  dC : ℕ
  /-- `A`'s splitting channel. -/
  Φ : Superop (F2V (2 * n)) (Fin dB × Fin dC)
  /-- `B`'s POVM on input `(u, v)`. -/
  B : F2V (2 * n) → F2V (2 * n) → ZMod 2 → Matrix (Fin dB) (Fin dB) ℂ
  /-- `C`'s POVM on input `(u, v)`. -/
  C : F2V (2 * n) → F2V (2 * n) → ZMod 2 → Matrix (Fin dC) (Fin dC) ℂ

/-- Admissibility: `Φ_A` is a channel and all POVMs are binary POVMs. -/
def MoEAdv.Valid {n : ℕ} (A : MoEAdv n) : Prop :=
  IsChannel A.Φ ∧ (∀ u v, IsBinPOVM (A.B u v)) ∧ ∀ u v, IsBinPOVM (A.C u v)

/-- **`Pr[Decisional-Coset-MOE_{A_moe}(1^λ) = 1]`** (Definition 38, steps 1–5, p. 62): the
experiment of `dcmoeWinA` with POVMs that do not see `A`. -/
def dcmoeWin {n : ℕ} (Adv : MoEAdv n) : ℝ :=
  dcmoeWinA ⟨Adv.dB, Adv.dC, Adv.Φ, fun _ => Adv.B, fun _ => Adv.C⟩

/-- The same adversary read as an adversary against Coset-UE (Lemma 10): `B`, `C` use their
POVM for the revealed key `k = (u, v)`. -/
def MoEAdv.toUE {n : ℕ} (Adv : MoEAdv n) : UEAdv (CosetKey n) (F2V (2 * n)) where
  dB := Adv.dB
  dC := Adv.dC
  Φ := Adv.Φ
  B k := Adv.B k.1.1 k.1.2
  C k := Adv.C k.1.1 k.1.2

/-- **An adversary for Decisional-Coset-MOE with post-split classical auxiliary information**
(Corollary 3, p. 72): besides `(u, v)`, `B` receives `z_B` and `C` receives `z_C`, where
`(z_B, z_C) ← Post(A, u, v)` for an arbitrary (possibly inefficient, randomized) classical
algorithm `Post`, i.e. an arbitrary probability distribution on pairs depending on `(A, u, v)`;
the two outputs may be arbitrarily correlated, and `Post` sees neither `s, t` nor the registers. -/
structure MoEAdvPost (n : ℕ) (ZB ZC : Type) where
  /-- `dim R1`. -/
  dB : ℕ
  /-- `dim R2`. -/
  dC : ℕ
  /-- `A`'s splitting channel. -/
  Φ : Superop (F2V (2 * n)) (Fin dB × Fin dC)
  /-- `B`'s POVM on input `(u, v, z_B)`. -/
  B : F2V (2 * n) → F2V (2 * n) → ZB → ZMod 2 → Matrix (Fin dB) (Fin dB) ℂ
  /-- `C`'s POVM on input `(u, v, z_C)`. -/
  C : F2V (2 * n) → F2V (2 * n) → ZC → ZMod 2 → Matrix (Fin dC) (Fin dC) ℂ

/-- Admissibility: `Φ_A` is a channel and all POVMs are binary POVMs. -/
def MoEAdvPost.Valid {n : ℕ} {ZB ZC : Type} (A : MoEAdvPost n ZB ZC) : Prop :=
  IsChannel A.Φ ∧ (∀ u v z, IsBinPOVM (A.B u v z)) ∧ ∀ u v z, IsBinPOVM (A.C u v z)

/-- **`Pr[win]` in the experiment of Corollary 3** (p. 72): Definition 38 where, after `(u, v)`
is sampled, `(z_B, z_C) ← Post(A, u, v)` and `B` gets `(u, v, z_B)`, `C` gets `(u, v, z_C)`.
`Post(A, u, v)` is a probability mass function on `ZB × ZC` (countable support); the expectation
over it is the sum over its support. -/
def dcmoeWinPost {n : ℕ} {ZB ZC : Type}
    (Post : Finset (F2V (2 * n)) → F2V (2 * n) → F2V (2 * n) → PMF (ZB × ZC))
    (Adv : MoEAdvPost n ZB ZC) : ℝ :=
  avg (subspacesDim (2 * n) n) fun A => avg Finset.univ fun s => avg Finset.univ fun t =>
    avg (A.erase 0) fun u => avg ((perpF A).erase 0) fun v =>
      ∑' z : ZB × ZC, (Post A u v z).toReal *
        reTr ((Adv.B u v z.1 (ip u t + ip v s) ⊗ₖ Adv.C u v z.2 (ip u t + ip v s)) *
          Adv.Φ (cosetState A s t))

/-- The constant of Theorem 20, `ϵ_{DCMOE,n} = (1/2)·√(2^{2n} / ((2^{2n} − 1)(2^{2n−1} − 1)))`
(p. 63, p. 73). -/
def epsDCMOE (n : ℕ) : ℝ :=
  (1 / 2) * Real.sqrt ((2 : ℝ) ^ (2 * n) / (((2 : ℝ) ^ (2 * n) - 1) * ((2 : ℝ) ^ (2 * n - 1) - 1)))

end DecCosetMoE


