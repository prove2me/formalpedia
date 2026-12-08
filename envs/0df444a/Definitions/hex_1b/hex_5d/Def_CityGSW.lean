-- Prove2me | Definitions.hex_1b.hex_5d.Def_CityGSW
-- name    : CityGSW
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:32:38.106428+00:00
-- url     : https://prove2.me/theorems/1b5de5e6-6f66-5180-8e72-a8232c8115f2
-- title:
--   The GSW homomorphic encryption scheme (definitions)
-- statement:
--   The model shared by every statement of the mission, over $\mathbb{Z}_q$ with $q=2^k$ ($k\ge0$).
--
--   - `Zq`, `absZ`, `bitq`, `bmat`: the ring $\mathbb{Z}_{2^k}$, the absolute value $|v|$ of the representative of $v$ in $(-q/2,q/2]$, a bit as an element of $\mathbb{Z}_q$, and a $0/1$ matrix read in $\mathbb{Z}_q$.
--   - `CT`, `G`, `Ginv`, `mul`, `nand`, `chain`: ciphertexts $C\in\mathbb{Z}_q^{\iota\times(\iota\times[k])}$, the gadget matrix $G=I\otimes(1,2,\dots,2^{k-1})$, bit decomposition $G^{-1}$, $C_1\boxdot C_2=C_1G^{-1}(C_2)$, $\mathrm{NAND}(C_1,C_2)=G-C_1\boxdot C_2$, and the right-associated chain $C_1\boxdot(C_2\boxdot(\cdots\boxdot(C_\ell\boxdot G)))$.
--   - `err`, `Noisy`: $\mathrm{err}_t(C,\mu)=t^{\mathsf T}C-\mu\,t^{\mathsf T}G$, and the predicate that every coordinate of it has absolute value at most $B$.
--   - `Circ`, `Circ.eval`, `Circ.depth`, `Circ.evalCT`: NAND formulas over input wires, their value, depth, and gate-by-gate evaluation on ciphertexts.
--   - `enc`, `isHigh`, `decBit`, `Row`, `skVec`, `pkMat`: encryption $AR+\mu G$ with binary coins $R$; the threshold test $\mathrm{val}(x)\in[q/4,3q/4)$; decryption of a bit from coordinate $(i_0,k-1)$ of $t^{\mathsf T}C$; the row index set $\{1,\dots,n\}\sqcup\{\ast\}$; the secret $t=(-s,1)$; the public key with rows $M^{\mathsf T}$ and last row $b$.
--   - `prob`, `sd`: probability of an event under uniform coins from a finite type (real valued), and statistical distance $\tfrac12\sum_z|\Pr[X=z]-\Pr[Y=z]|$.
--   - `Samp`, `Samp.Bdd`, `Samp.vec`: a distribution on $\mathbb{Z}_q$ as a map from a finite nonempty coin type, boundedness, and vectors of independent samples.
--   - `LWEAdv`, `advLWE`: decision-LWE distinguishers (arbitrary functions with finite nonempty coins) and the advantage $|\Pr[D(M,Ms+e)=1]-\Pr[D(M,u)=1]|$ with uniform $M,s,u$ and $e\gets\chi^m$.
--   - `PK`, `EC`, `CPAAdv`, `advCPA`: public keys, encryption coins, IND-CPA adversaries for bit encryption, and $|\Pr[\mathcal{A}(pk,\mathrm{Enc}(pk,1))=1]-\Pr[\mathcal{A}(pk,\mathrm{Enc}(pk,0))=1]|$.
--   - `gswRed`: the LWE distinguisher built from a CPA adversary: use $(M,b)$ as public key, encrypt a uniform bit with fresh coins, output whether the adversary guessed the bit.
-- source:
--   C. Gentry, A. Sahai, B. Waters, Homomorphic Encryption from Learning with Errors: Conceptually-Simpler, Asymptotically-Faster, Attribute-Based, CRYPTO 2013, https://eprint.iacr.org/2013/340; J. Alperin-Sheriff, C. Peikert, Faster Bootstrapping with Polynomial Error, CRYPTO 2014, https://eprint.iacr.org/2014/094; D. Micciancio, C. Peikert, Trapdoors for Lattices: Simpler, Tighter, Faster, Smaller, EUROCRYPT 2012, https://eprint.iacr.org/2011/501; O. Regev, On Lattices, Learning with Errors, Random Linear Codes, and Cryptography, STOC 2005 / J. ACM 2009, https://arxiv.org/abs/2401.03703 (cited by content; internal numbering not checked)

import Mathlib

/-!
# The GSW homomorphic encryption scheme

Self-contained definitions for the Gentry–Sahai–Waters encryption scheme (CRYPTO 2013) in the
gadget-matrix presentation of Alperin-Sheriff–Peikert (CRYPTO 2014), over `ℤ_q` with `q = 2^k`.

Conventions.
* `Zq k = ZMod (2^k)`; no field structure is used anywhere.
* Rows of a ciphertext are indexed by a finite type `ι` (for the scheme, `Row n = Fin n ⊕ Unit`,
  i.e. `n + 1` rows); columns by `ι × Fin k`, so a ciphertext has `N = |ι|·k` columns.
* The gadget matrix is `G = I ⊗ (1, 2, …, 2^(k-1))`; `Ginv C` is the `0/1` matrix of bits of
  the entries of `C`, so that `G * Ginv C = C`.
* A ciphertext `C` encrypts `μ ∈ ℤ_q` under the secret row vector `t` with error
  `err t C μ = tᵗ C − μ · tᵗ G`; `Noisy t C μ B` says every coordinate of the error has absolute
  value at most `B` (centred representative in `(-q/2, q/2]`).
* Probabilities are uniform averages over finite types, real valued. Adversaries are arbitrary
  functions with a finite nonempty coin type; the LWE reduction `gswRed` is defined here.
-/

namespace CityGSW

open Matrix

/-- The ring `ℤ_q` for `q = 2^k`. -/
abbrev Zq (k : ℕ) : Type := ZMod (2 ^ k)

/-- Distance of `v ∈ ℤ_q` to `0`: the absolute value of its representative in `(-q/2, q/2]`. -/
def absZ {k : ℕ} (v : Zq k) : ℕ := v.valMinAbs.natAbs

/-- A bit as an element of `ℤ_q`. -/
def bitq (k : ℕ) (b : Bool) : Zq k := if b then 1 else 0

/-- A `0/1` matrix as a matrix over `ℤ_q`. -/
def bmat {α β : Type} (k : ℕ) (R : Matrix α β Bool) : Matrix α β (Zq k) := R.map (bitq k)

/-! ## Gadget matrix and ciphertext operations -/

/-- Ciphertexts: matrices in `ℤ_q^{ι × (ι × [k])}`. -/
abbrev CT (ι : Type) (k : ℕ) : Type := Matrix ι (ι × Fin k) (Zq k)

/-- The gadget matrix `G = I ⊗ (1, 2, …, 2^(k-1))`: `G i (i', j) = 2^j` if `i = i'`, else `0`. -/
def G (ι : Type) [DecidableEq ι] (k : ℕ) : CT ι k :=
  fun i p => if i = p.1 then (2 : Zq k) ^ (p.2 : ℕ) else 0

/-- Bit decomposition `G⁻¹` of a matrix with rows indexed by `ι`: the `((i, j), c)` entry is the
`j`-th bit of the canonical representative of `C i c`, as an element of `ℤ_q`. -/
def Ginv {ι κ : Type} {k : ℕ} (C : Matrix ι κ (Zq k)) : Matrix (ι × Fin k) κ (Zq k) :=
  fun p c => if (C p.1 c).val.testBit (p.2 : ℕ) then 1 else 0

/-- Homomorphic multiplication `C₁ ⊡ C₂ = C₁ · G⁻¹(C₂)`. -/
def mul {ι : Type} [Fintype ι] {k : ℕ} (C₁ C₂ : CT ι k) : CT ι k := C₁ * Ginv C₂

/-- Homomorphic NAND `G − C₁ ⊡ C₂`. -/
def nand {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (C₁ C₂ : CT ι k) : CT ι k :=
  G ι k - mul C₁ C₂

/-- Right-associated product chain `C₁ ⊡ (C₂ ⊡ (⋯ ⊡ (C_ℓ ⊡ G)))`; the empty chain is `G`. -/
def chain {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} : List (CT ι k) → CT ι k
  | [] => G ι k
  | C :: Cs => mul C (chain Cs)

/-- The error vector of `C` as an encryption of `μ` under `t`: `tᵗ C − μ · tᵗ G`. -/
def err {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k) (C : CT ι k) (μ : Zq k) :
    ι × Fin k → Zq k :=
  t ᵥ* C - μ • (t ᵥ* G ι k)

/-- `C` encrypts `μ` under `t` with error of `ℓ∞` norm at most `B`. -/
def Noisy {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (t : ι → Zq k) (C : CT ι k) (μ : Zq k)
    (B : ℕ) : Prop :=
  ∀ p, absZ (err t C μ p) ≤ B

/-! ## NAND circuits -/

/-- NAND circuits (formulas) over input wires `V`. -/
inductive Circ (V : Type) : Type
  | input : V → Circ V
  | nand : Circ V → Circ V → Circ V

/-- Value of a circuit on an input assignment. -/
def Circ.eval {V : Type} (x : V → Bool) : Circ V → Bool
  | .input v => x v
  | .nand a b => !(a.eval x && b.eval x)

/-- Depth of a circuit (inputs have depth `0`). -/
def Circ.depth {V : Type} : Circ V → ℕ
  | .input _ => 0
  | .nand a b => max a.depth b.depth + 1

/-- Homomorphic evaluation: each gate is `nand` on ciphertexts. -/
def Circ.evalCT {V ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (cts : V → CT ι k) :
    Circ V → CT ι k
  | .input v => cts v
  | .nand a b => CityGSW.nand (a.evalCT cts) (b.evalCT cts)

/-! ## Encryption and decryption -/

/-- Encryption of `μ ∈ ℤ_q` under the public matrix `A ∈ ℤ_q^{ι × m}` with coins
`R ∈ {0,1}^{m × N}`: `A R + μ G`. -/
def enc {ι : Type} [DecidableEq ι] {k m : ℕ} (A : Matrix ι (Fin m) (Zq k)) (μ : Zq k)
    (R : Matrix (Fin m) (ι × Fin k) Bool) : CT ι k :=
  A * bmat k R + μ • G ι k

/-- Threshold test: `x` is closer to `q/2` than to `0`, i.e. `x.val ∈ [q/4, 3q/4)`. -/
def isHigh (k : ℕ) (x : Zq k) : Bool :=
  decide (2 ^ k ≤ 4 * x.val ∧ 4 * x.val < 3 * 2 ^ k)

/-- Decryption of a bit: threshold the coordinate `(i₀, k-1)` of `tᵗ C`, which is
`μ · t_{i₀} · 2^(k-1) + error`. Used with `t i₀ = 1`. -/
def decBit {ι : Type} [Fintype ι] {k : ℕ} (hk : 0 < k) (t : ι → Zq k) (i₀ : ι) (C : CT ι k) :
    Bool :=
  isHigh k ((t ᵥ* C) (i₀, ⟨k - 1, by omega⟩))

/-- Row indices of the scheme: `n` rows for the LWE matrix and one for the LWE vector. -/
abbrev Row (n : ℕ) : Type := Fin n ⊕ Unit

/-- The secret row vector `t = (−s, 1)`. -/
def skVec {n k : ℕ} (s : Fin n → Zq k) : Row n → Zq k := Sum.elim (-s) (fun _ => 1)

/-- The public matrix built from `(M, b) ∈ ℤ_q^{m×n} × ℤ_q^m`: the `(n+1) × m` matrix with rows
`Mᵗ` and last row `b`. With `b = M s + e`, `skVec s ᵥ* pkMat M b = e`. -/
def pkMat {n m k : ℕ} (M : Matrix (Fin m) (Fin n) (Zq k)) (b : Fin m → Zq k) :
    Matrix (Row n) (Fin m) (Zq k) :=
  Matrix.fromRows Mᵀ (Matrix.of fun _ : Unit => b)

/-! ## Probability, LWE and IND-CPA -/

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Statistical distance between the laws of `X` and `Y` under uniform coins:
`(1/2) · Σ_z |Pr[X = z] - Pr[Y = z]|`. -/
noncomputable def sd {Ω₁ Ω₂ Z : Type*} [Fintype Ω₁] [Fintype Ω₂] [Fintype Z]
    (X : Ω₁ → Z) (Y : Ω₂ → Z) : ℝ :=
  (1 / 2) * ∑ z, |prob (fun ω => X ω = z) - prob (fun ω => Y ω = z)|

/-- A distribution on `ℤ_q`, given as a map from uniform coins in a finite nonempty type. -/
structure Samp (k : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  samp : Ω → Zq k

attribute [instance] Samp.fintypeΩ Samp.nonemptyΩ

/-- Every sample has absolute value at most `B`. -/
def Samp.Bdd {k : ℕ} (χ : Samp k) (B : ℕ) : Prop := ∀ ω, absZ (χ.samp ω) ≤ B

/-- A vector of independent samples. -/
def Samp.vec {k : ℕ} (χ : Samp k) {m : ℕ} (ω : Fin m → χ.Ω) : Fin m → Zq k :=
  fun i => χ.samp (ω i)

/-- A decision-LWE distinguisher for `m` samples in dimension `n`: sees `(M, b)` with
`M ∈ ℤ_q^{m×n}` and `b ∈ ℤ_q^m`. -/
structure LWEAdv (k n m : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → Matrix (Fin m) (Fin n) (Zq k) → (Fin m → Zq k) → Bool

attribute [instance] LWEAdv.fintypeΩ LWEAdv.nonemptyΩ

/-- Decision-LWE advantage (uniform secret): `b = M s + e` with uniform `M`, `s` and `e ← χᵐ`,
versus uniform `b`. -/
noncomputable def advLWE {k n m : ℕ} (χ : Samp k) (D : LWEAdv k n m) : ℝ :=
  |prob (fun w : D.Ω × Matrix (Fin m) (Fin n) (Zq k) × (Fin n → Zq k) × (Fin m → χ.Ω) =>
      D.run w.1 w.2.1 (w.2.1 *ᵥ w.2.2.1 + χ.vec w.2.2.2) = true) -
    prob (fun w : D.Ω × Matrix (Fin m) (Fin n) (Zq k) × (Fin m → Zq k) =>
      D.run w.1 w.2.1 w.2.2 = true)|

/-- Public keys of the scheme. -/
abbrev PK (k n m : ℕ) : Type := Matrix (Row n) (Fin m) (Zq k)

/-- Encryption coins of the scheme. -/
abbrev EC (k n m : ℕ) : Type := Matrix (Fin m) (Row n × Fin k) Bool

/-- An IND-CPA adversary for bit encryption: sees the public key and a ciphertext. -/
structure CPAAdv (k n m : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → PK k n m → CT (Row n) k → Bool

attribute [instance] CPAAdv.fintypeΩ CPAAdv.nonemptyΩ

/-- IND-CPA advantage of GSW bit encryption with `pk = pkMat M (M s + e)`, uniform `M`, `s`,
`e ← χᵐ`: `|Pr[A(pk, Enc(pk, 1)) = 1] − Pr[A(pk, Enc(pk, 0)) = 1]|`. -/
noncomputable def advCPA {k n m : ℕ} (χ : Samp k) (A : CPAAdv k n m) : ℝ :=
  |prob (fun w : A.Ω × Matrix (Fin m) (Fin n) (Zq k) × (Fin n → Zq k) × (Fin m → χ.Ω) ×
        EC k n m =>
      A.run w.1 (pkMat w.2.1 (w.2.1 *ᵥ w.2.2.1 + χ.vec w.2.2.2.1))
        (enc (pkMat w.2.1 (w.2.1 *ᵥ w.2.2.1 + χ.vec w.2.2.2.1)) (bitq k true) w.2.2.2.2)
        = true) -
    prob (fun w : A.Ω × Matrix (Fin m) (Fin n) (Zq k) × (Fin n → Zq k) × (Fin m → χ.Ω) ×
        EC k n m =>
      A.run w.1 (pkMat w.2.1 (w.2.1 *ᵥ w.2.2.1 + χ.vec w.2.2.2.1))
        (enc (pkMat w.2.1 (w.2.1 *ᵥ w.2.2.1 + χ.vec w.2.2.2.1)) (bitq k false) w.2.2.2.2)
        = true)|

/-- LWE reduction for GSW: use `pkMat M b` as public key, encrypt a uniform bit `μ` with fresh
coins, output whether the adversary guesses `μ`. One call to the adversary. -/
def gswRed {k n m : ℕ} (A : CPAAdv k n m) : LWEAdv k n m where
  Ω := A.Ω × Bool × EC k n m
  run w M b := A.run w.1 (pkMat M b) (enc (pkMat M b) (bitq k w.2.1) w.2.2) == w.2.1

end CityGSW


