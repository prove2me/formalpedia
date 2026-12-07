-- Prove2me | Definitions.hex_19.hex_27.Def_CitySHE
-- name    : CitySHE
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T23:25:33.176759+00:00
-- url     : https://prove2.me/theorems/19279aac-dd88-5035-b0a7-94c37828536c
-- title:
--   Sparse-LPN GSW ciphertexts, good distributions and the CHKV somewhat homomorphic scheme
-- statement:
--   Shared model for Construction 3.2 of Corrigan-Gibbs, Henzinger, Kalai and Vaikuntanathan (EUROCRYPT 2025). Let $F=\mathbb Z_q$, secret dimension $n$, $\ell=n+1$, and $\mathrm{ext}(s)=\tilde s=(-s,1)\in F^{\ell}$. All probabilities are over uniform coins from finite types.
--
--   **Ciphertexts.** A matrix ciphertext is an $\ell\times\ell$ matrix over $F$. $\mathsf{gswEnc}(s,\mu;A,e)=[A\mid As+e+\mu\tilde s]$ for $A\in F^{\ell\times n}$, $e\in F^\ell$. $\mathsf{regEnc}(t,\mu;a,e)=(a,\langle a,t\rangle+e+\mu)\in F^{\ell}$. $\mathsf{expand}(C_{\mathrm{ek}},c)=\sum_{i<\ell}c_i\,C_{\mathrm{ek},i}$. The error of $C$ for message $\mu$ under $s$ is $\mathsf{errV}(C,\mu,s)=C\tilde s-\mu\tilde s$. $\mathsf{wt}$ counts nonzero entries.
--
--   **Goodness.** A distribution $D$ on matrices (a map from a finite coin type) is $(t,\varepsilon)$-good for $\mu$ under $s$ if every row of every matrix in its support has at most $t$ nonzero entries, and for every coordinate $i$, $\Pr[\mathsf{errV}(D,\mu,s)_i\ne0]\le\varepsilon$.
--
--   **Samplers.** A sampler $S$ fixes finite coin types and arbitrary maps for the noise $\in F$, sparse rows $\in F^n$ and sparse matrices; from these it builds sparse-LPN GSW encryptions $S.\mathsf{gsw}$ and Regev encryptions $S.\mathsf{reg}$. The paper's Bernoulli noise and sparse distributions are instances.
--
--   **Linearly homomorphic encryption.** An abstract LHE $\Psi$ over $F$ with key generation, encryption, decryption and evaluation of linear functions; $\mathsf{LinOK}(\Psi,k)$ states correct linear evaluation for the key from coins $k$.
--
--   **The scheme.** $\mathsf{ekOf}$ outputs $(\mathrm{ek}_{\mathrm{LHE}},\ (\mathsf{gswEnc}(s,\tilde t_i))_{i<\ell},\ (\mathrm{LHE.Enc}(\tilde s_i))_{i<\ell})$; inputs are Regev encryptions under $t$, expanded with $\mathsf{expand}$; $\mathsf{compact}$ evaluates the last row of a matrix ciphertext linearly on the LHE ciphertexts; decryption is LHE decryption.
--
--   **Games.** SHE semantic security $\mathrm{Adv}^{\mathrm{she}}$ (the adversary sees the evaluation key, chooses two message vectors, and receives Regev encryptions of one of them); decisional sparse LPN $\mathrm{Adv}^{\mathrm{lpn}}$; KDM security of sparse diagonal LPN $\mathrm{Adv}^{\mathrm{kdm}}$ (Lemma 2.4); LHE semantic security $\mathrm{Adv}^{\mathrm{lhe}}$. All are $|\Pr[1\mid b=0]-\Pr[1\mid b=1]|$.
--
--   **Fixed black-box reductions** $\mathsf{lheRed}$, $\mathsf{kdmRed}$, $\mathsf{lpnRed}$ are defined before any sampler, scheme or adversary is quantified.
-- source:
--   H. Corrigan-Gibbs, A. Henzinger, Y. T. Kalai, V. Vaikuntanathan, Somewhat Homomorphic Encryption from Linear Homomorphism and Sparse LPN, EUROCRYPT 2025, https://eprint.iacr.org/2024/1760 (Construction 3.2, Theorem 3.1, Lemma 2.4, Appendix B Claims B.1-B.5)

import Mathlib

/-!
# Somewhat homomorphic encryption from sparse LPN and linear homomorphism
(Corrigan-Gibbs, Henzinger, Kalai, Vaikuntanathan, EUROCRYPT 2025)

Notation: `F = ZMod q`, secret dimension `n`, and `ℓ = n + 1`. For `s ∈ Fⁿ`, `ext s = (-s, 1)`.

* Samplers `Samp q n`: a noise sampler (Bernoulli noise in the paper), a sparse-row sampler
  for Regev ciphertexts, and a sparse "diagonal" matrix sampler for GSW ciphertexts. Every
  sampler is a function of uniform finite coins, so the paper's distributions are instances.
* `gswEnc s μ A e = [A | A s + e + μ · ext s]`, Regev encryption `regEnc`, `expand`, and the
  error `errV C μ s = C · ext s - μ · ext s`. Homomorphic addition and multiplication are
  matrix addition and multiplication.
* An abstract linearly homomorphic secret-key scheme `LHE q n` and Construction 3.2:
  `ekOf` (key generation), `Samp.reg` (encryption under `t`), `expand`, `compact`, and LHE
  decryption.
* Games: decisional sparse LPN `advLPN`, KDM security of sparse diagonal LPN `advKDM`
  (Lemma 2.4), LHE semantic security `advLHE`, and SHE semantic security `advSHE`.
* Fixed black-box reductions `lheRed`, `kdmRed`, `lpnRed`.
* `Good D s μ t ε`: every matrix in the support of `D` has at most `t` nonzero entries per
  row, and every coordinate of the error is nonzero with probability at most `ε`.

All randomness is uniform over finite types; adversaries have finite coin sets.
-/

namespace CitySHE

open Matrix

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

variable {q n : ℕ} [NeZero q]

/-- The extended key `(-s, 1) ∈ F^{n+1}`. -/
def ext (s : Fin n → ZMod q) : Fin (n + 1) → ZMod q :=
  Fin.snoc (α := fun _ => ZMod q) (fun i => -s i) 1

/-- Ciphertext matrices `F^{(n+1)×(n+1)}`. -/
abbrev Mat (q n : ℕ) := Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod q)

/-- `[A | b]`: append the column `b` to the `(n+1) × n` matrix `A`. -/
def glue (A : Matrix (Fin (n + 1)) (Fin n) (ZMod q)) (b : Fin (n + 1) → ZMod q) : Mat q n :=
  Matrix.of fun i => Fin.snoc (α := fun _ => ZMod q) (A i) (b i)

/-- GSW-style sparse-LPN encryption `[A | A s + e + μ · ext s]`. -/
def gswEnc (s : Fin n → ZMod q) (μ : ZMod q) (A : Matrix (Fin (n + 1)) (Fin n) (ZMod q))
    (e : Fin (n + 1) → ZMod q) : Mat q n :=
  glue A (A *ᵥ s + e + μ • ext s)

/-- Regev-style sparse-LPN encryption `(a, ⟨a, t⟩ + e + μ)`. -/
def regEnc (t : Fin n → ZMod q) (μ : ZMod q) (a : Fin n → ZMod q) (e : ZMod q) :
    Fin (n + 1) → ZMod q :=
  Fin.snoc (α := fun _ => ZMod q) a (a ⬝ᵥ t + e + μ)

/-- `Expand(ek, c) = Σᵢ cᵢ · C_ek,i`. -/
def expand (cek : Fin (n + 1) → Mat q n) (c : Fin (n + 1) → ZMod q) : Mat q n :=
  ∑ i, c i • cek i

/-- Error of a ciphertext matrix `C` for message `μ` and key `s`: `C · ext s - μ · ext s`. -/
def errV (C : Mat q n) (μ : ZMod q) (s : Fin n → ZMod q) : Fin (n + 1) → ZMod q :=
  C *ᵥ ext s - μ • ext s

/-- Number of nonzero entries of a vector. -/
def wt {m : ℕ} (v : Fin m → ZMod q) : ℕ := (Finset.univ.filter fun j => v j ≠ 0).card

/-- A distribution `D` on ciphertext matrices (uniform coins `Ω`) is `(t, ε)`-good for message
`μ` and key `s`: every row of every matrix in its support has at most `t` nonzero entries,
and each coordinate of the error is nonzero with probability at most `ε`. -/
def Good {Ω : Type} [Fintype Ω] (D : Ω → Mat q n) (s : Fin n → ZMod q) (μ : ZMod q) (t : ℕ)
    (ε : ℝ) : Prop :=
  (∀ ω i, wt (D ω i) ≤ t) ∧ ∀ i, prob (fun ω => errV (D ω) μ s i ≠ 0) ≤ ε

/-! ## Samplers -/

/-- Samplers from uniform finite coins: noise `NC → F`, sparse rows `RS → Fⁿ`, and sparse
diagonal matrices `DS → F^{(n+1)×n}`. -/
structure Samp (q n : ℕ) where
  NC : Type
  RS : Type
  DS : Type
  [fintypeNC : Fintype NC]
  [fintypeRS : Fintype RS]
  [fintypeDS : Fintype DS]
  noise : NC → ZMod q
  row : RS → (Fin n → ZMod q)
  mat : DS → Matrix (Fin (n + 1)) (Fin n) (ZMod q)

attribute [instance] Samp.fintypeNC Samp.fintypeRS Samp.fintypeDS

/-- Coins of one GSW encryption: a sparse matrix and `n + 1` noise samples. -/
abbrev Samp.GC (S : Samp q n) := S.DS × (Fin (n + 1) → S.NC)

/-- GSW encryption with sampled coins. -/
def Samp.gsw (S : Samp q n) (s : Fin n → ZMod q) (μ : ZMod q) (g : S.GC) : Mat q n :=
  gswEnc s μ (S.mat g.1) (fun j => S.noise (g.2 j))

/-- Regev encryption with sampled coins. -/
def Samp.reg (S : Samp q n) (t : Fin n → ZMod q) (μ : ZMod q) (r : S.RS × S.NC) :
    Fin (n + 1) → ZMod q :=
  regEnc t μ (S.row r.1) (S.noise r.2)

/-! ## Linearly homomorphic encryption -/

/-- A secret-key linearly homomorphic encryption scheme over `F`, evaluating linear functions
`x ↦ ⟨f, x⟩` on `n + 1` ciphertexts. -/
structure LHE (q n : ℕ) where
  SK : Type
  EK : Type
  CT : Type
  KC : Type
  RC : Type
  [fintypeKC : Fintype KC]
  [fintypeRC : Fintype RC]
  keygen : KC → SK × EK
  enc : SK → ZMod q → RC → CT
  eval : EK → (Fin (n + 1) → ZMod q) → (Fin (n + 1) → CT) → CT
  dec : SK → CT → ZMod q

attribute [instance] LHE.fintypeKC LHE.fintypeRC

/-- Linear homomorphism for the key pair from coins `k`: evaluating `f` on fresh encryptions
of `x` decrypts to `⟨f, x⟩`. -/
def LinOK (Ψ : LHE q n) (k : Ψ.KC) : Prop :=
  ∀ (f x : Fin (n + 1) → ZMod q) (r : Fin (n + 1) → Ψ.RC),
    Ψ.dec (Ψ.keygen k).1 (Ψ.eval (Ψ.keygen k).2 f (fun i => Ψ.enc (Ψ.keygen k).1 (x i) (r i))) =
      f ⬝ᵥ x

/-! ## The SHE scheme (Construction 3.2) -/

/-- Evaluation key: LHE evaluation key, GSW encryptions `C_ek,i`, LHE ciphertexts `ctᵢ`. -/
abbrev EK (Ψ : LHE q n) := Ψ.EK × (Fin (n + 1) → Mat q n) × (Fin (n + 1) → Ψ.CT)

/-- Key-generation coins: LHE key coins, `s`, `t`, GSW coins, LHE encryption coins. -/
abbrev KC (S : Samp q n) (Ψ : LHE q n) :=
  Ψ.KC × (Fin n → ZMod q) × (Fin n → ZMod q) × (Fin (n + 1) → S.GC) × (Fin (n + 1) → Ψ.RC)

/-- `Gen`: `C_ek,i = GSWEnc(s, ext t i)` and `ctᵢ = LHE.Enc(sk_LHE, ext s i)`. -/
def ekOf (S : Samp q n) (Ψ : LHE q n) (k : KC S Ψ) : EK Ψ :=
  ((Ψ.keygen k.1).2, fun i => S.gsw k.2.1 (ext k.2.2.1 i) (k.2.2.2.1 i),
    fun i => Ψ.enc (Ψ.keygen k.1).1 (ext k.2.1 i) (k.2.2.2.2 i))

/-- `Compact`: evaluate the linear function given by the last row of `C` on the LHE
encryptions of `ext s`. -/
def compact (Ψ : LHE q n) (ek : EK Ψ) (C : Mat q n) : Ψ.CT :=
  Ψ.eval ek.1 (C (Fin.last n)) ek.2.2

/-! ## Semantic security of the SHE scheme -/

/-- An SHE adversary for `m` messages: sees the evaluation key, picks two message vectors,
then guesses from the `m` Regev ciphertexts. -/
structure SHEAdv (Ψ : LHE q n) (m : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  choose : Ω → EK Ψ → (Fin m → ZMod q) × (Fin m → ZMod q)
  guess : Ω → EK Ψ → (Fin m → Fin (n + 1) → ZMod q) → Bool

attribute [instance] SHEAdv.fintypeΩ

/-- SHE semantic-security game with challenge bit `b`: the ciphertexts encrypt `u` (`b`
false) or `v` (`b` true) under `t`. -/
def sheOut (S : Samp q n) (Ψ : LHE q n) {m : ℕ} (A : SHEAdv Ψ m) (b : Bool)
    (w : A.Ω × KC S Ψ × (Fin m → S.RS × S.NC)) : Bool :=
  A.guess w.1 (ekOf S Ψ w.2.1) (fun j =>
    S.reg w.2.1.2.2.1
      ((if b then (A.choose w.1 (ekOf S Ψ w.2.1)).2 else (A.choose w.1 (ekOf S Ψ w.2.1)).1) j)
      (w.2.2 j))

/-- SHE semantic-security advantage. -/
noncomputable def advSHE (S : Samp q n) (Ψ : LHE q n) {m : ℕ} (A : SHEAdv Ψ m) : ℝ :=
  |prob (fun w => sheOut S Ψ A false w = true) - prob (fun w => sheOut S Ψ A true w = true)|

/-! ## Assumptions -/

/-- A sparse-LPN distinguisher on `m` samples `(aⱼ, bⱼ)`. -/
structure LPNAdv (q n m : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → (Fin m → (Fin n → ZMod q) × ZMod q) → Bool

attribute [instance] LPNAdv.fintypeΩ

/-- Decisional sparse LPN: `bⱼ = ⟨aⱼ, t⟩ + eⱼ` with uniform `t`, versus uniform `bⱼ`; the rows
`aⱼ` come from the sparse-row sampler. -/
noncomputable def advLPN (S : Samp q n) {m : ℕ} (D : LPNAdv q n m) : ℝ :=
  |prob (fun w : D.Ω × (Fin n → ZMod q) × (Fin m → S.RS × S.NC) =>
      D.run w.1 (fun j => (S.row (w.2.2 j).1, S.row (w.2.2 j).1 ⬝ᵥ w.2.1 + S.noise (w.2.2 j).2))
        = true) -
    prob (fun w : D.Ω × (Fin m → S.RS × ZMod q) =>
      D.run w.1 (fun j => (S.row (w.2 j).1, (w.2 j).2)) = true)|

/-- A KDM distinguisher for sparse diagonal LPN: picks messages `μ ∈ F^{n+1}` from its coins,
then sees `n + 1` pairs `(Aᵢ, bᵢ)`. -/
structure KDMAdv (q n : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  msg : Ω → Fin (n + 1) → ZMod q
  run : Ω → (Fin (n + 1) → Matrix (Fin (n + 1)) (Fin n) (ZMod q) × (Fin (n + 1) → ZMod q)) →
    Bool

attribute [instance] KDMAdv.fintypeΩ

/-- KDM security of sparse diagonal LPN (Lemma 2.4): `bᵢ = Aᵢ s + eᵢ + μᵢ · ext s` with
uniform `s`, versus uniform `bᵢ`. -/
noncomputable def advKDM (S : Samp q n) (D : KDMAdv q n) : ℝ :=
  |prob (fun w : D.Ω × (Fin n → ZMod q) × (Fin (n + 1) → S.GC) =>
      D.run w.1 (fun i => (S.mat (w.2.2 i).1,
        S.mat (w.2.2 i).1 *ᵥ w.2.1 + (fun j => S.noise ((w.2.2 i).2 j)) +
          D.msg w.1 i • ext w.2.1)) = true) -
    prob (fun w : D.Ω × (Fin (n + 1) → S.DS × (Fin (n + 1) → ZMod q)) =>
      D.run w.1 (fun i => (S.mat (w.2 i).1, (w.2 i).2)) = true)|

/-- An LHE adversary: sees the LHE evaluation key, picks two vectors in `F^{n+1}`, then
guesses from their encryptions. -/
structure LHEAdv (Ψ : LHE q n) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  choose : Ω → Ψ.EK → (Fin (n + 1) → ZMod q) × (Fin (n + 1) → ZMod q)
  guess : Ω → Ψ.EK → (Fin (n + 1) → Ψ.CT) → Bool

attribute [instance] LHEAdv.fintypeΩ

/-- Semantic security of the LHE scheme for vectors of `n + 1` messages. -/
noncomputable def advLHE (Ψ : LHE q n) (B : LHEAdv Ψ) : ℝ :=
  |prob (fun w : B.Ω × Ψ.KC × (Fin (n + 1) → Ψ.RC) =>
      B.guess w.1 (Ψ.keygen w.2.1).2 (fun i =>
        Ψ.enc (Ψ.keygen w.2.1).1 ((B.choose w.1 (Ψ.keygen w.2.1).2).1 i) (w.2.2 i)) = true) -
    prob (fun w : B.Ω × Ψ.KC × (Fin (n + 1) → Ψ.RC) =>
      B.guess w.1 (Ψ.keygen w.2.1).2 (fun i =>
        Ψ.enc (Ψ.keygen w.2.1).1 ((B.choose w.1 (Ψ.keygen w.2.1).2).2 i) (w.2.2 i)) = true)|

/-! ## Reductions -/

/-- Run the SHE adversary with challenge bit `b` on evaluation key `ek`, where the Regev
ciphertext of message `μ` at position `j` is `ct j μ`. -/
def runA (Ψ : LHE q n) {m : ℕ} (A : SHEAdv Ψ m) (b : Bool) (ω : A.Ω) (ek : EK Ψ)
    (ct : Fin m → ZMod q → Fin (n + 1) → ZMod q) : Bool :=
  A.guess ω ek (fun j =>
    ct j ((if b then (A.choose ω ek).2 else (A.choose ω ek).1) j))

/-- LHE reduction (side `b`): challenge vectors `ext s` and `0`; everything else is honest. -/
def lheRed (S : Samp q n) (Ψ : LHE q n) {m : ℕ} (A : SHEAdv Ψ m) (b : Bool) : LHEAdv Ψ where
  Ω := A.Ω × (Fin n → ZMod q) × (Fin n → ZMod q) × (Fin (n + 1) → S.GC) ×
    (Fin m → S.RS × S.NC)
  choose w _ := (ext w.2.1, 0)
  guess w ekL cts :=
    runA Ψ A b w.1 (ekL, fun i => S.gsw w.2.1 (ext w.2.2.1 i) (w.2.2.2.1 i), cts)
      (fun j μ => S.reg w.2.2.1 μ (w.2.2.2.2 j))

/-- KDM reduction (side `b`): the LHE ciphertexts encrypt zeros, the KDM challenge becomes
`C_ek`, with messages `ext t` (`zero = false`) or `0` (`zero = true`). -/
def kdmRed (S : Samp q n) (Ψ : LHE q n) {m : ℕ} (A : SHEAdv Ψ m) (b zero : Bool) :
    KDMAdv q n where
  Ω := A.Ω × Ψ.KC × (Fin (n + 1) → Ψ.RC) × (Fin n → ZMod q) × (Fin m → S.RS × S.NC)
  msg w := if zero then 0 else ext w.2.2.2.1
  run w P :=
    runA Ψ A b w.1
      ((Ψ.keygen w.2.1).2, fun i => glue (P i).1 (P i).2,
        fun i => Ψ.enc (Ψ.keygen w.2.1).1 0 (w.2.2.1 i))
      (fun j μ => S.reg w.2.2.2.1 μ (w.2.2.2.2 j))

/-- Sparse-LPN reduction (side `b`): the LHE ciphertexts encrypt zeros, `C_ek,i` encrypt `0`
under `s`, and the LPN samples `(aⱼ, βⱼ)` become the ciphertexts `(aⱼ, βⱼ + μⱼ)`. -/
def lpnRed (S : Samp q n) (Ψ : LHE q n) {m : ℕ} (A : SHEAdv Ψ m) (b : Bool) : LPNAdv q n m where
  Ω := A.Ω × Ψ.KC × (Fin (n + 1) → Ψ.RC) × (Fin n → ZMod q) × (Fin (n + 1) → S.GC)
  run w P :=
    runA Ψ A b w.1
      ((Ψ.keygen w.2.1).2, fun i => S.gsw w.2.2.2.1 0 (w.2.2.2.2 i),
        fun i => Ψ.enc (Ψ.keygen w.2.1).1 0 (w.2.2.1 i))
      (fun j μ => Fin.snoc (α := fun _ => ZMod q) (P j).1 ((P j).2 + μ))

end CitySHE


