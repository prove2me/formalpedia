-- Prove2me | Definitions.hex_db.hex_ed.Def_CityLPN
-- name    : CityLPN
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:29:34.6483+00:00
-- url     : https://prove2.me/theorems/dbeda868-ac88-5511-8b1a-f0805d0f8762
-- title:
--   Learning parity with noise: noise samplers, LPN games, Alekhnovich-style encryption and HB authentication
-- statement:
--   The model shared by every statement of the mission; everything is over $\mathbb{F}_2$ (`ZMod 2`) and index sets are finite types. `prob` is the uniform counting probability on a finite type ($0$ on an empty type) and `wt` the Hamming weight. A `Noise` sampler is a finite nonempty coin type with a map `bit` to $\mathbb{F}_2$; `rate` $= \Pr[\text{bit} = 1]$; `ber a d` is the Bernoulli sampler of rate $a/d$ ($a \le d$) and `N.xor N'` the sum of two independent noise bits. `binTail k τ t` $= \Pr[\mathrm{Bin}(k,\tau) > t]$. A distinguisher `Dist ι κ` is an arbitrary function with a finite coin set, of a matrix $M \in \mathbb{F}_2^{\iota\times\kappa}$ and labels $y \in \mathbb{F}_2^\iota$. `advLPN N D` $= |\Pr[D(M, Ms+e) = 1] - \Pr[D(M,u) = 1]|$ with $M, s, u$ uniform and $e$ i.i.d. noise; `advNF N D` is the same with $s$ i.i.d. noise (normal form). Alekhnovich-style bit encryption with rows $I$ and columns $J$: `alekPK` $= (A, As+e)$, `alekSK` $= s$, `alekEnc` $(\mu) = (r^{\mathsf T}A + e_1, \langle r,b\rangle + e_2 + \mu)$, `alekDec` $= c_2 - \langle c_1, s\rangle$; games `cpaReal`, `cpaRand`, `advROR` (honest public key and encryption of $\mu$ versus a uniform pair), `advCPA` (encryptions of $0$ versus $1$); fixed reductions `alekRed1`, `alekRed2` to normal-form LPN. `bkwLabel` is the label of an LPN sample whose $a$-vector is split into two blocks. HB authentication: `hbVerify` (accept iff $\mathrm{wt}(z - Cs) \le t$), the passive attack game `hbWin`, and the fixed reduction `hbRed` to decisional LPN.
-- source:
--   M. Alekhnovich, More on average case vs approximation complexity, FOCS 2003, https://doi.org/10.1109/SFCS.2003.1238204; B. Applebaum, D. Cash, C. Peikert, A. Sahai, Fast cryptographic primitives and circular-secure encryption based on hard learning problems, CRYPTO 2009, https://doi.org/10.1007/978-3-642-03356-8_35; A. Blum, A. Kalai, H. Wasserman, Noise-tolerant learning, the parity problem, and the statistical query model, J. ACM 2003, https://arxiv.org/abs/cs/0010022; I. Damgård, S. Park, Is public-key encryption based on LPN practical?, 2012, https://eprint.iacr.org/2012/699; N. Döttling, J. Müller-Quade, A. Nascimento, IND-CCA secure cryptography based on a variant of the LPN problem, ASIACRYPT 2012, https://doi.org/10.1007/978-3-642-34961-4_30; N. Hopper, M. Blum, Secure human identification protocols, ASIACRYPT 2001, https://doi.org/10.1007/3-540-45682-1_4; A. Juels, S. Weis, Authenticating pervasive devices with human protocols, CRYPTO 2005, https://doi.org/10.1007/11535218_18; J. Katz, J. S. Shin, Parallel and concurrent security of the HB and HB+ protocols, EUROCRYPT 2006, https://eprint.iacr.org/2005/461; M. Matsui, Linear cryptanalysis method for DES cipher, EUROCRYPT 1993, https://doi.org/10.1007/3-540-48285-7_33; K. Pietrzak, Cryptography from learning parity with noise, SOFSEM 2012, https://doi.org/10.1007/978-3-642-27660-6_9

import Mathlib

/-!
# Learning parity with noise: piling-up, Alekhnovich-style encryption, BKW, and HB

Everything is over `ZMod 2`. Index sets (samples, secret coordinates, rounds) are finite types.

* `prob E`: probability of `E` under the uniform distribution on a finite type.
* `Noise`: a noise bit sampled from uniform finite coins, `bit : NC → ZMod 2`, with
  `rate = Pr[bit = 1]`. `ber a d` is the Bernoulli sampler of rate `a / d` (`a ≤ d`); `N.xor N'`
  is the sum of two independent noise bits.
* `advLPN N D`: decisional LPN, `(M, M s + e)` versus `(M, u)`, with `M` a uniform `ι × κ`
  matrix, `s` uniform, `e` i.i.d. noise. `advNF N D`: the same with the secret `s` drawn from
  the noise distribution (normal form).
* Alekhnovich-style bit encryption in the "dual Regev / LPR" form: `pk = (A, A s + e)`,
  `Enc(μ) = (r A + e₁, ⟨r, b⟩ + e₂ + μ)`, `Dec = c₂ - ⟨c₁, s⟩`; all of `s, e, r, e₁, e₂` are noise.
  Games `advROR` (real versus uniform public key and ciphertext), `advCPA` (left-or-right), fixed reductions
  `alekRed1`, `alekRed2`.
* `bkwLabel`: the label of an LPN sample whose `a`-vector is split into two blocks.
* HB authentication: `hbVerify`, the passive attack game `hbWin`, the fixed reduction `hbRed`,
  and the binomial tail `binTail`.

Adversaries and distinguishers are arbitrary functions with a finite coin set.
-/

namespace CityLPN

open Matrix

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Hamming weight of a vector over `ZMod 2`. -/
def wt {ι : Type} [Fintype ι] (v : ι → ZMod 2) : ℕ := (Finset.univ.filter fun i => v i ≠ 0).card

/-! ## Noise -/

/-- A noise-bit sampler: `bit c` for uniform coins `c : NC`. -/
structure Noise where
  NC : Type
  [fintypeNC : Fintype NC]
  [nonemptyNC : Nonempty NC]
  bit : NC → ZMod 2

attribute [instance] Noise.fintypeNC Noise.nonemptyNC

/-- The noise rate `τ = Pr[bit = 1]`. -/
noncomputable def Noise.rate (N : Noise) : ℝ := prob (fun c : N.NC => N.bit c = 1)

/-- A vector of independent noise bits. -/
def Noise.vec (N : Noise) {ι : Type} (c : ι → N.NC) : ι → ZMod 2 := fun i => N.bit (c i)

/-- The Bernoulli sampler with coins `Fin d`: the bit is `1` iff the coin is `< a`
(rate `a / d` when `a ≤ d`). -/
def ber (a d : ℕ) [NeZero d] : Noise where
  NC := Fin d
  bit c := if c.val < a then 1 else 0

/-- The sum of two independent noise bits. -/
def Noise.xor (N N' : Noise) : Noise where
  NC := N.NC × N'.NC
  bit c := N.bit c.1 + N'.bit c.2

/-- Upper binomial tail `Pr[Bin(k, τ) > t] = Σ_{t < w ≤ k} C(k, w) τ^w (1 - τ)^(k - w)`. -/
noncomputable def binTail (k : ℕ) (τ : ℝ) (t : ℕ) : ℝ :=
  ∑ w ∈ (Finset.range (k + 1)).filter (fun w => t < w),
    (k.choose w : ℝ) * τ ^ w * (1 - τ) ^ (k - w)

/-! ## The LPN assumptions -/

section Games

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- A distinguisher on `ι` samples with secret coordinates `κ`: sees a matrix and labels. -/
structure Dist (ι κ : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → Matrix ι κ (ZMod 2) → (ι → ZMod 2) → Bool

attribute [instance] Dist.fintypeΩ

/-- Decisional LPN advantage: `(M, M s + e)` with uniform `M`, uniform `s`, i.i.d. noise `e`,
versus `(M, u)` with uniform `u`. -/
noncomputable def advLPN (N : Noise) (D : Dist ι κ) : ℝ :=
  |prob (fun w : D.Ω × Matrix ι κ (ZMod 2) × (κ → ZMod 2) × (ι → N.NC) =>
      D.run w.1 w.2.1 (w.2.1 *ᵥ w.2.2.1 + N.vec w.2.2.2) = true) -
    prob (fun w : D.Ω × Matrix ι κ (ZMod 2) × (ι → ZMod 2) =>
      D.run w.1 w.2.1 w.2.2 = true)|

/-- Normal-form decisional LPN advantage: as `advLPN`, but the secret is i.i.d. noise. -/
noncomputable def advNF (N : Noise) (D : Dist ι κ) : ℝ :=
  |prob (fun w : D.Ω × Matrix ι κ (ZMod 2) × (κ → N.NC) × (ι → N.NC) =>
      D.run w.1 w.2.1 (w.2.1 *ᵥ N.vec w.2.2.1 + N.vec w.2.2.2) = true) -
    prob (fun w : D.Ω × Matrix ι κ (ZMod 2) × (ι → ZMod 2) =>
      D.run w.1 w.2.1 w.2.2 = true)|

end Games

/-! ## Alekhnovich-style encryption

Rows are indexed by `I`, columns by `J`. -/

section Alek

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- Public keys `(A, b)`. -/
abbrev PK (I J : Type) := Matrix I J (ZMod 2) × (I → ZMod 2)

/-- Ciphertexts `(c₁, c₂)`. -/
abbrev CT (J : Type) := (J → ZMod 2) × ZMod 2

/-- Key-generation coins: `A`, and coins for the secret `s` and the noise `e`. -/
abbrev KC (N : Noise) (I J : Type) := Matrix I J (ZMod 2) × (J → N.NC) × (I → N.NC)

/-- Encryption coins: coins for `r`, `e₁`, `e₂`. -/
abbrev EC (N : Noise) (I J : Type) := (I → N.NC) × (J → N.NC) × N.NC

/-- `pk = (A, A s + e)`. -/
def alekPK (N : Noise) (k : KC N I J) : PK I J := (k.1, k.1 *ᵥ N.vec k.2.1 + N.vec k.2.2)

/-- `sk = s`. -/
def alekSK (N : Noise) (k : KC N I J) : J → ZMod 2 := N.vec k.2.1

/-- `Enc(pk, μ) = (r A + e₁, ⟨r, b⟩ + e₂ + μ)`. -/
def alekEnc (N : Noise) (pk : PK I J) (μ : ZMod 2) (c : EC N I J) : CT J :=
  (N.vec c.1 ᵥ* pk.1 + N.vec c.2.1, N.vec c.1 ⬝ᵥ pk.2 + N.bit c.2.2 + μ)

/-- `Dec(s, (c₁, c₂)) = c₂ - ⟨c₁, s⟩`. -/
def alekDec (s : J → ZMod 2) (c : CT J) : ZMod 2 := c.2 - c.1 ⬝ᵥ s

/-- A chosen-plaintext adversary for bit encryption: sees `pk` and a ciphertext. -/
structure CPAAdv (I J : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → PK I J → CT J → Bool

attribute [instance] CPAAdv.fintypeΩ

/-- Probability that the adversary outputs `true` on an honest encryption of `μ`. -/
noncomputable def cpaReal (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) : ℝ :=
  prob (fun w : A.Ω × KC N I J × EC N I J =>
    A.run w.1 (alekPK N w.2.1) (alekEnc N (alekPK N w.2.1) μ w.2.2) = true)

/-- Probability that the adversary outputs `true` on a uniform public key and a uniform
ciphertext. -/
noncomputable def cpaRand (A : CPAAdv I J) : ℝ :=
  prob (fun w : A.Ω × PK I J × CT J => A.run w.1 w.2.1 w.2.2 = true)

/-- Real-or-random advantage for message `μ`: honest public key and encryption of `μ`, versus
a uniform pair of public key and ciphertext. -/
noncomputable def advROR (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) : ℝ :=
  |cpaReal N A μ - cpaRand A|

/-- IND-CPA (left-or-right) advantage for bit encryption. -/
noncomputable def advCPA (N : Noise) (A : CPAAdv I J) : ℝ :=
  |cpaReal N A 0 - cpaReal N A 1|

/-- First reduction (public key): the normal-form challenge `(M, y)` with samples `I` and
secret coordinates `J` is used as the public key; the ciphertext of `μ` is honest. -/
def alekRed1 (N : Noise) (A : CPAAdv I J) (μ : ZMod 2) : Dist I J where
  Ω := A.Ω × EC N I J
  run w M y := A.run w.1 (M, y) (alekEnc N (M, y) μ w.2)

/-- Second reduction (ciphertext): the normal-form challenge `(M, y)` has samples `Option J`
and secret coordinates `I`. Its matrix is read as `[A | b]ᵀ`, giving the public key `(A, b)`,
and its labels as the ciphertext `(y restricted to J, y none + μ)`. -/
def alekRed2 (A : CPAAdv I J) (μ : ZMod 2) : Dist (Option J) I where
  Ω := A.Ω
  run ω M y :=
    A.run ω (fun i j => M (some j) i, fun i => M none i) (fun j => y (some j), y none + μ)

end Alek

/-! ## BKW -/

/-- Label of an LPN sample whose `a`-vector is split as `(u, x)`, with secret `(s₁, s₂)` and
noise coin `c`: `⟨u, s₁⟩ + ⟨x, s₂⟩ + bit c`. -/
def bkwLabel {κ₁ κ₂ : Type} [Fintype κ₁] [Fintype κ₂] (N : Noise) (s₁ : κ₁ → ZMod 2)
    (s₂ : κ₂ → ZMod 2) (z : (κ₁ → ZMod 2) × (κ₂ → ZMod 2) × N.NC) : ZMod 2 :=
  z.1 ⬝ᵥ s₁ + z.2.1 ⬝ᵥ s₂ + N.bit z.2.2

/-! ## HB authentication

Rounds are indexed by `ρ`, key coordinates by `κ`, eavesdropped sessions by `Q`. -/

section HB

variable {Q ρ κ : Type} [Fintype Q] [Fintype ρ] [Fintype κ] [DecidableEq Q] [DecidableEq ρ]
  [DecidableEq κ]

/-- The reader accepts responses `z` to challenges `C` under key `s` iff at most `t` of them
differ from `C s`. -/
def hbVerify (s : κ → ZMod 2) (t : ℕ) (C : Matrix ρ κ (ZMod 2)) (z : ρ → ZMod 2) : Prop :=
  wt (z - C *ᵥ s) ≤ t

/-- A passive HB adversary: sees `Q` honest transcripts (challenges and responses), then
answers a fresh challenge matrix. -/
structure HBAdv (Q ρ κ : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → (Q → Matrix ρ κ (ZMod 2) × (ρ → ZMod 2)) → Matrix ρ κ (ZMod 2) → (ρ → ZMod 2)

attribute [instance] HBAdv.fintypeΩ

/-- Success probability of a passive attack: uniform key, `Q` honest transcripts with uniform
challenges and noisy responses, a fresh uniform challenge; the adversary's response must be
accepted with threshold `t`. -/
noncomputable def hbWin (N : Noise) (t : ℕ) (A : HBAdv Q ρ κ) : ℝ :=
  prob (fun w : A.Ω × (κ → ZMod 2) × (Q → Matrix ρ κ (ZMod 2) × (ρ → N.NC)) ×
      Matrix ρ κ (ZMod 2) =>
    hbVerify w.2.1 t w.2.2.2
      (A.run w.1 (fun i => ((w.2.2.1 i).1, (w.2.2.1 i).1 *ᵥ w.2.1 + N.vec (w.2.2.1 i).2))
        w.2.2.2))

/-- Reduction from passive HB security to LPN. The LPN challenge has samples `Option Q × ρ`:
the blocks `some i` are the transcripts, the block `none` gives the fresh challenge matrix
and reference labels. Output `true` iff the adversary's response is within distance `u` of
the reference labels. -/
def hbRed (A : HBAdv Q ρ κ) (u : ℕ) : Dist (Option Q × ρ) κ where
  Ω := A.Ω
  run ω M y :=
    decide (wt (A.run ω (fun i => (fun r j => M (some i, r) j, fun r => y (some i, r)))
      (fun r j => M (none, r) j) - fun r => y (none, r)) ≤ u)

end HB

end CityLPN


