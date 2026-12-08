-- Prove2me | Definitions.hex_d6.hex_3c.Def_CityNTRU
-- name    : CityNTRU
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T22:29:35.268352+00:00
-- url     : https://prove2.me/theorems/d63c0fca-661f-5dcb-983c-d956ac005c77
-- title:
--   NTRU: convolution ring, NTRUEncrypt, the NTRU lattice, and the NTRU / Ring-LWE games (definitions)
-- statement:
--   The model shared by every statement of the mission. **Convolution ring.** For $N\ge1$, an element of $\mathbb{Z}[x]/(x^N-1)$ is its coefficient vector `a : ZMod N → ℤ` and an element of $\mathbb{Z}_q[x]/(x^N-1)$ is `a : ZMod N → ZMod q`. `conv a b` is the cyclic convolution $(a*b)_k=\sum_ia_ib_{k-i}$, `one` its unit, `rot a` $=x\cdot a$, `ev1 a` $=a(1)=\sum_ia_i$. `red q` reduces coefficients mod $q$; `lift` is the centred lift, the representative of each coefficient in $(-q/2,q/2]$. `normInf a` $=\|a\|_\infty$ and `normOne a` $=\|a\|_1$. **NTRUEncrypt.** `pubKey p q fq g` $=p\cdot f_q*g\bmod q$ (for a given $f_q$; that $f_q$ inverts $f$ mod $q$ is a hypothesis of the theorems); `enc q h r m` $=r*h+m\bmod q$; `encSS p q h s e m` $=h*s+p\,e+m\bmod q$; `decA q f c` is the centred lift of $f*c\bmod q$ and `dec p q f fp c` $=f_p*\mathrm{decA}\bmod p$. **NTRU lattice.** `latticeSet q h` $=\{(u,v)\in\mathbb{Z}^{2N}:v\equiv u*h\pmod q\}$. **Abstract scheme and games.** `prob` is the uniform probability on a finite type. Over a finite commutative ring $R$ with $p\in R$: a `KeySampler` maps finite uniform coins to a unit $f$ and an element $g$, with public key `pk` $=p\,g/f$; a `Sampler` maps coins to $R$; a `Dist` is a distinguisher and a `CPAAdv` an IND-CPA adversary, both arbitrary functions of finite uniform coins. `advCPA` $=|2\Pr[b'=b]-1|$ for the scheme with ciphertext $h\,s+p\,e+\mathrm{emb}(m_b)$; `advNTRU` $=|\Pr[D(g/f)=1]-\Pr[D(u)=1]|$ with $u$ uniform in $R$; `advRLWE` $=|\Pr[D(a,as+e)=1]-\Pr[D(a,u)=1]|$ with $a,u$ uniform in $R$ and $s,e$ drawn from the sampler (one sample). `ntruRed` and `rlweRed` are the two fixed reductions, which use the adversary as a black box.
-- source:
--   J. Hoffstein, J. Pipher, J. H. Silverman, NTRU: a ring-based public key cryptosystem, ANTS-III 1998; D. Coppersmith, A. Shamir, Lattice attacks on NTRU, EUROCRYPT 1997; D. Stehlé, R. Steinfeld, Making NTRU as secure as worst-case problems over ideal lattices, EUROCRYPT 2011, https://eprint.iacr.org/2013/004 (cited by content; internal numbering not checked)

import Mathlib

/-!
# NTRU: encryption, the NTRU lattice, and security from NTRU + Ring-LWE

Definitions for

* J. Hoffstein, J. Pipher, J. H. Silverman, *NTRU: a ring-based public key cryptosystem*,
  ANTS-III 1998 (HPS98);
* D. Coppersmith, A. Shamir, *Lattice attacks on NTRU*, EUROCRYPT 1997 (CS97);
* D. Stehlé, R. Steinfeld, *Making NTRU as secure as worst-case problems over ideal lattices*,
  EUROCRYPT 2011, eprint 2013/004 (SS11).

**Concrete part.** The convolution ring `ℤ[x]/(x^N - 1)` is the type `ZMod N → ℤ` of coefficient
vectors with the cyclic convolution `conv`; `ZMod N → ZMod q` with the same `conv` is
`ℤ_q[x]/(x^N - 1)`. `red q` reduces coefficients mod `q`, `lift` takes centred representatives
in `(-q/2, q/2]`, `normInf` and `normOne` are the coefficient norms. `pubKey`, `enc`, `dec` are
NTRUEncrypt (HPS98); `encSS` is the ciphertext `h·s + p·e + m` of SS11; `lattice q h` is the
NTRU lattice of CS97.

**Abstract part.** Over an arbitrary finite commutative ring `R` (in place of `R_q`) with a
plaintext modulus `p : R`: a key sampler `KeySampler R`, an error sampler `Sampler R`, the
IND-CPA game `advCPA` of the scheme `pk = p·g/f`, `ct = pk·s + p·e + m`, the decisional NTRU
game `advNTRU` (`g/f` versus uniform), the one-sample normal-form Ring-LWE game `advRLWE`, and
the two fixed reductions `ntruRed`, `rlweRed`.

All randomness is uniform over finite types; adversaries are arbitrary functions of finite coins.
-/

namespace CityNTRU

/-! ## The convolution ring -/

section Conv

variable {N : ℕ} [NeZero N]

/-- Cyclic convolution: `(a * b)_k = ∑_i a_i b_{k-i}`, the product of `ℤ[x]/(x^N - 1)` (for
integer coefficients) and of `ℤ_q[x]/(x^N - 1)` (for coefficients in `ZMod q`). -/
def conv {α : Type*} [CommSemiring α] (a b : ZMod N → α) : ZMod N → α :=
  fun k => ∑ i : ZMod N, a i * b (k - i)

/-- The unit `1 = x^0` of the convolution ring. -/
def one {α : Type*} [CommSemiring α] : ZMod N → α :=
  fun k => if k = 0 then 1 else 0

/-- Multiplication by `x`: `(x·a)_k = a_{k-1}`. -/
def rot {α : Type*} (a : ZMod N → α) : ZMod N → α :=
  fun k => a (k - 1)

/-- Evaluation at `x = 1`: the sum of the coefficients. -/
def ev1 {α : Type*} [CommSemiring α] (a : ZMod N → α) : α :=
  ∑ i : ZMod N, a i

/-- Coefficientwise reduction mod `q`. -/
def red (q : ℕ) (a : ZMod N → ℤ) : ZMod N → ZMod q :=
  fun i => (a i : ZMod q)

/-- Coefficientwise centred lift: representatives in `(-q/2, q/2]`. -/
def lift {q : ℕ} (a : ZMod N → ZMod q) : ZMod N → ℤ :=
  fun i => (a i).valMinAbs

/-- `‖a‖_∞`: the largest absolute value of a coefficient. -/
def normInf (a : ZMod N → ℤ) : ℕ :=
  Finset.univ.sup (fun i => (a i).natAbs)

/-- `‖a‖_1`: the sum of the absolute values of the coefficients. For a ternary `a`
(coefficients in `{-1, 0, 1}`) this is the number of nonzero coefficients. -/
def normOne (a : ZMod N → ℤ) : ℕ :=
  ∑ i : ZMod N, (a i).natAbs

/-! ## NTRUEncrypt (HPS98) -/

/-- The public key `h = p · f_q⁻¹ * g mod q`, where `fq` is the inverse of `f` mod `q`. -/
def pubKey (p q : ℕ) (fq : ZMod N → ZMod q) (g : ZMod N → ℤ) : ZMod N → ZMod q :=
  (p : ZMod q) • conv fq (red q g)

/-- Encryption of `m` with blinding polynomial `r`: `e = r * h + m mod q`. -/
def enc (q : ℕ) (h : ZMod N → ZMod q) (r m : ZMod N → ℤ) : ZMod N → ZMod q :=
  conv (red q r) h + red q m

/-- The ciphertext `c = h * s + p·e + m mod q` of SS11 (with `e = 0` and `s = r` this is
`enc`). -/
def encSS (p q : ℕ) (h : ZMod N → ZMod q) (s e m : ZMod N → ℤ) : ZMod N → ZMod q :=
  conv (red q s) h + (p : ZMod q) • red q e + red q m

/-- First decryption step: `a = ` centred lift of `f * c mod q`. -/
def decA (q : ℕ) (f : ZMod N → ℤ) (c : ZMod N → ZMod q) : ZMod N → ℤ :=
  lift (conv (red q f) c)

/-- Decryption: `f_p⁻¹ * a mod p`, where `fp` is the inverse of `f` mod `p`. -/
def dec (p q : ℕ) (f : ZMod N → ℤ) (fp : ZMod N → ZMod p) (c : ZMod N → ZMod q) :
    ZMod N → ZMod p :=
  conv fp (red p (decA q f c))

/-! ## The NTRU lattice (CS97) -/

/-- The NTRU lattice `L_h = {(u, v) ∈ ℤ^{2N} : v ≡ u * h (mod q)}`, as a set. -/
def latticeSet (q : ℕ) (h : ZMod N → ZMod q) : Set ((ZMod N → ℤ) × (ZMod N → ℤ)) :=
  {w | red q w.2 = conv (red q w.1) h}

end Conv

/-! ## Probability -/

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## The abstract scheme and its games (SS11) -/

/-- A key sampler over `R`: from uniform coins `Ω`, a unit `f` (the secret key) and an
element `g`. -/
structure KeySampler (R : Type) [CommRing R] where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  f : Ω → Rˣ
  g : Ω → R

attribute [instance] KeySampler.fintypeΩ KeySampler.nonemptyΩ

/-- A distribution on `R`, given as the image of uniform coins `Ω` (the "small" sampler). -/
structure Sampler (R : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  draw : Ω → R

attribute [instance] Sampler.fintypeΩ Sampler.nonemptyΩ

/-- A distinguisher with input in `X` and uniform coins `Ω`. -/
structure Dist (X : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  guess : Ω → X → Bool

attribute [instance] Dist.fintypeΩ Dist.nonemptyΩ

/-- An IND-CPA adversary with messages in `M`: from its coins and the public key it picks
`(m₀, m₁)`, then guesses the bit from the public key and the challenge ciphertext. -/
structure CPAAdv (R M : Type) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  choose : Ω → R → M × M
  guess : Ω → R → R → Bool

attribute [instance] CPAAdv.fintypeΩ CPAAdv.nonemptyΩ

/-- Select `m₀` (`b = false`) or `m₁` (`b = true`). -/
def sel {α : Type*} (b : Bool) (x : α × α) : α := if b then x.2 else x.1

section Abstract

variable {R : Type} [CommRing R] [Fintype R] {M : Type}

/-- The public key `h = p · g / f`. -/
def KeySampler.pk (K : KeySampler R) (p : R) (ω : K.Ω) : R :=
  p * (K.g ω * ((K.f ω)⁻¹ : Rˣ))

/-- The IND-CPA game. Coins: the adversary's `ω`, the bit `b`, the key coins and the coins of
`s` and `e`. The public key is `h = p·g/f`, the challenge is `h·s + p·e + emb(m_b)`; the
adversary wins if it outputs `b`. -/
def cpaWin (p : R) (emb : M → R) (K : KeySampler R) (χ : Sampler R) (A : CPAAdv R M)
    (w : A.Ω × Bool × K.Ω × χ.Ω × χ.Ω) : Prop :=
  A.guess w.1 (K.pk p w.2.2.1)
      (K.pk p w.2.2.1 * χ.draw w.2.2.2.1 + p * χ.draw w.2.2.2.2 +
        emb (sel w.2.1 (A.choose w.1 (K.pk p w.2.2.1)))) = w.2.1

/-- IND-CPA advantage `|2·Pr[b' = b] - 1|`. -/
noncomputable def advCPA (p : R) (emb : M → R) (K : KeySampler R) (χ : Sampler R)
    (A : CPAAdv R M) : ℝ :=
  |2 * prob (cpaWin p emb K χ A) - 1|

/-- Decisional NTRU advantage of `D`: distinguish `g / f` (for sampled keys) from a uniform
element of `R`. -/
noncomputable def advNTRU (K : KeySampler R) (D : Dist R) : ℝ :=
  |prob (fun w : D.Ω × K.Ω => D.guess w.1 (K.g w.2 * ((K.f w.2)⁻¹ : Rˣ)) = true) -
    prob (fun w : D.Ω × R => D.guess w.1 w.2 = true)|

/-- One-sample normal-form Ring-LWE advantage of `D`: distinguish `(a, a·s + e)` with `a`
uniform in `R` and `s, e` drawn from `χ`, from a uniform pair `(a, u)`. -/
noncomputable def advRLWE (χ : Sampler R) (D : Dist (R × R)) : ℝ :=
  |prob (fun w : D.Ω × R × χ.Ω × χ.Ω =>
      D.guess w.1 (w.2.1, w.2.1 * χ.draw w.2.2.1 + χ.draw w.2.2.2) = true) -
    prob (fun w : D.Ω × R × R => D.guess w.1 (w.2.1, w.2.2) = true)|

/-- The reduction to decisional NTRU. On input `h₀` it samples `b`, `s`, `e` itself, sets
`h = p·h₀`, runs `A` on the public key `h` and the ciphertext `h·s + p·e + emb(m_b)`, and
outputs `1` iff `A` guesses `b`. -/
def ntruRed (p : R) (emb : M → R) (χ : Sampler R) (A : CPAAdv R M) : Dist R where
  Ω := A.Ω × Bool × χ.Ω × χ.Ω
  guess w h₀ :=
    decide (A.guess w.1 (p * h₀)
      (p * h₀ * χ.draw w.2.2.1 + p * χ.draw w.2.2.2 +
        emb (sel w.2.1 (A.choose w.1 (p * h₀)))) = w.2.1)

/-- The reduction to Ring-LWE. On input `(a, y)` it samples `b`, sets `h = p·a`, runs `A` on
the public key `h` and the ciphertext `p·y + emb(m_b)`, and outputs `1` iff `A` guesses `b`. -/
def rlweRed (p : R) (emb : M → R) (A : CPAAdv R M) : Dist (R × R) where
  Ω := A.Ω × Bool
  guess w ay :=
    decide (A.guess w.1 (p * ay.1)
      (p * ay.2 + emb (sel w.2 (A.choose w.1 (p * ay.1)))) = w.2)

end Abstract

end CityNTRU


