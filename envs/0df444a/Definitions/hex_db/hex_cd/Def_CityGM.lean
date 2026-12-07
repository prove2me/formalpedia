-- Prove2me | Definitions.hex_db.hex_cd.Def_CityGM
-- name    : CityGM
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-06T16:31:55.566803+00:00
-- url     : https://prove2.me/theorems/dbcd22ad-8272-571f-94fe-cf90d0afa492
-- title:
--   Quadratic residuosity, Rabin squaring and Goldwasser–Micali encryption
-- statement:
--   Keys are pairs of distinct odd primes $p, q$ with $N = pq$. Defines the quadratic residues $\mathcal{QR}_N$, the Jacobi-symbol-one units $\mathcal J_N$ and pseudo-squares $\mathcal{PQR}_N = \mathcal J_N \setminus \mathcal{QR}_N$ (as finite sets of units of $\mathbb Z/N$); QR distinguishers and their advantage $|\Pr_{z\gets\mathcal{QR}_N}[B(z)=1] - \Pr_{z\gets\mathcal{PQR}_N}[B(z)=1]|$; bitwise Goldwasser–Micali encryption $x^b r^2$ with decryption by Euler's criterion mod $p$; the $\ell$-bit IND-CPA game with public key uniform in $\mathcal{PQR}_N$ and the fixed reduction $\mathsf{gmRed}$ (challenge used as public key); square-root and factoring algorithms with Rabin's fixed reduction $\gcd(A(r^2) - r, N)$; and the Blum-integer square root $\mathrm{CRT}(y^{(p+1)/4}, y^{(q+1)/4})$. Adversaries are unbounded with finite nonempty coin sets; all probabilities are uniform.
-- source:
--   Goldwasser–Micali, "Probabilistic encryption", JCSS 28(2), 1984, https://doi.org/10.1016/0022-0000(84)90070-9; Rabin, "Digitalized signatures and public-key functions as intractable as factorization", MIT/LCS/TR-212, 1979; Katz–Lindell, Introduction to Modern Cryptography (3rd ed.), §15.4 (Goldwasser–Micali), §15.5 (Rabin), §9.2 (Chinese remaindering)

import Mathlib

/-!
# Quadratic residuosity, Rabin squaring and Goldwasser–Micali encryption

* A key `Key` consists of distinct odd primes `p, q`; the modulus is `N = p * q`.
* `qrSet k` is the set of quadratic residues among the units of `ZMod N`, `jSet k` the units
  with Jacobi symbol `(u / N) = 1`, and `pqrSet k = jSet k \ qrSet k` the pseudo-squares.
* The quadratic residuosity (QR) problem for `N`: distinguish a uniform element of `qrSet k`
  from a uniform element of `pqrSet k`.
* Goldwasser–Micali (GM84): the public key is a pseudo-square `x`; a bit `b` is encrypted as
  `x ^ b * r ^ 2` with `r` a uniform unit, and decrypted with Euler's criterion modulo `p`.
* Rabin: computing square roots modulo `N` versus factoring `N`.
* Adversaries are computationally unbounded with finite, nonempty coin sets, and are indexed by
  the modulus they attack (concrete, per-key security); all bounds are exact. Fixed reductions
  (`gmRed`, `rabinRed`) are defined before any adversary.

All randomness is uniform over finite types.
-/

namespace CityGM

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Keys and residuosity classes -/

/-- A key: distinct odd primes `p` and `q`. -/
structure Key where
  p : ℕ
  q : ℕ
  hp : p.Prime
  hq : q.Prime
  hpq : p ≠ q
  hp2 : p ≠ 2
  hq2 : q ≠ 2

/-- The modulus `N = p * q`. -/
def Key.N (k : Key) : ℕ := k.p * k.q

instance Key.neZero (k : Key) : NeZero k.N := ⟨Nat.mul_ne_zero k.hp.ne_zero k.hq.ne_zero⟩

instance Key.factP (k : Key) : Fact k.p.Prime := ⟨k.hp⟩

instance Key.factQ (k : Key) : Fact k.q.Prime := ⟨k.hq⟩

/-- A Blum key: both primes are `3 mod 4`. -/
structure BlumKey extends Key where
  hp3 : p % 4 = 3
  hq3 : q % 4 = 3

/-- Quadratic residues: units of `ZMod N` that are squares of units. -/
noncomputable def qrSet (k : Key) : Finset (ZMod k.N)ˣ := by
  classical
  exact Finset.univ.filter (fun u => IsSquare u)

/-- Units with Jacobi symbol `(u / N) = 1`. -/
noncomputable def jSet (k : Key) : Finset (ZMod k.N)ˣ := by
  classical
  exact Finset.univ.filter (fun u => jacobiSym ((u : ZMod k.N).val : ℤ) k.N = 1)

/-- Pseudo-squares: Jacobi symbol `1` but not a square. -/
noncomputable def pqrSet (k : Key) : Finset (ZMod k.N)ˣ := jSet k \ qrSet k

/-- The residue of `a ∈ ZMod N` modulo a natural number `m` (meaningful for `m ∣ N`). -/
def red {N : ℕ} (m : ℕ) (a : ZMod N) : ZMod m := (a.val : ZMod m)

/-! ## The quadratic residuosity problem -/

/-- A QR distinguisher for modulus `N`: on an element of `ZMod N` it outputs a bit. -/
structure QRDist (N : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  guess : Ω → ZMod N → Bool

attribute [instance] QRDist.fintypeΩ QRDist.nonemptyΩ

/-- `Pr[B(z) = 1]` for `z` uniform in `qrSet k`. -/
noncomputable def probQR (k : Key) (B : QRDist k.N) : ℝ :=
  prob (fun w : B.Ω × {u // u ∈ qrSet k} => B.guess w.1 ((w.2 : (ZMod k.N)ˣ) : ZMod k.N) = true)

/-- `Pr[B(z) = 1]` for `z` uniform in `pqrSet k`. -/
noncomputable def probPQR (k : Key) (B : QRDist k.N) : ℝ :=
  prob (fun w : B.Ω × {u // u ∈ pqrSet k} => B.guess w.1 ((w.2 : (ZMod k.N)ˣ) : ZMod k.N) = true)

/-- QR advantage: `|Pr[B(z) = 1 : z ← QR_N] - Pr[B(z) = 1 : z ← PQR_N]|`. -/
noncomputable def advQR (k : Key) (B : QRDist k.N) : ℝ := |probQR k B - probPQR k B|

/-! ## Goldwasser–Micali encryption -/

/-- Encrypt the bit `b` under public key `x` with coins `r`: `x ^ b * r ^ 2`. -/
def gmEncBit {N : ℕ} (x : (ZMod N)ˣ) (b : Bool) (r : (ZMod N)ˣ) : ZMod N :=
  ((x ^ (if b then 1 else 0) * r ^ 2 : (ZMod N)ˣ) : ZMod N)

/-- Bitwise encryption of an `ℓ`-bit message. -/
def gmEnc {N ℓ : ℕ} (x : (ZMod N)ˣ) (m : Fin ℓ → Bool) (r : Fin ℓ → (ZMod N)ˣ) :
    Fin ℓ → ZMod N :=
  fun i => gmEncBit x (m i) (r i)

/-- Decrypt with the secret factor `p` (Euler's criterion): output `1` iff
`c ^ ((p - 1) / 2) ≢ 1 (mod p)`. -/
def gmDec (k : Key) (c : ZMod k.N) : Bool :=
  decide (red k.p c ^ ((k.p - 1) / 2) ≠ 1)

/-- An IND-CPA adversary against `ℓ`-bit GM encryption with modulus `N`. Given the public key
it chooses two messages; given the public key and the challenge ciphertext it guesses which
message was encrypted. -/
structure CPAAdv (N ℓ : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  choose : Ω → ZMod N → (Fin ℓ → Bool) × (Fin ℓ → Bool)
  guess : Ω → ZMod N → (Fin ℓ → ZMod N) → Bool

attribute [instance] CPAAdv.fintypeΩ CPAAdv.nonemptyΩ

/-- The IND-CPA game: public key `x` uniform in `pqrSet k`, adversary coins, challenge bit `b`
and encryption coins `r`; the adversary wins iff it outputs `b`. -/
def cpaWin (k : Key) {ℓ : ℕ} (A : CPAAdv k.N ℓ)
    (w : {u // u ∈ pqrSet k} × A.Ω × Bool × (Fin ℓ → (ZMod k.N)ˣ)) : Prop :=
  let x : (ZMod k.N)ˣ := w.1
  let m := A.choose w.2.1 (x : ZMod k.N)
  A.guess w.2.1 (x : ZMod k.N) (gmEnc x (if w.2.2.1 then m.2 else m.1) w.2.2.2) = w.2.2.1

/-- IND-CPA advantage `|2 Pr[win] - 1|`. -/
noncomputable def advCPA (k : Key) {ℓ : ℕ} (A : CPAAdv k.N ℓ) : ℝ :=
  |2 * prob (cpaWin k A) - 1|

/-- **The GM reduction.** On a challenge `z`, use `z` as the public key, run `A` to get two
messages, encrypt message `b` for a uniform bit `b`, and output `1` iff `A` guesses `b`. (A non-unit challenge, which never occurs, is answered `0`.) -/
noncomputable def gmRed {N ℓ : ℕ} [NeZero N] (A : CPAAdv N ℓ) : QRDist N where
  Ω := A.Ω × Bool × (Fin ℓ → (ZMod N)ˣ)
  guess w z := by
    classical
    exact if h : IsUnit z then
      let x : (ZMod N)ˣ := h.unit
      let m := A.choose w.1 z
      decide (A.guess w.1 z (gmEnc x (if w.2.1 then m.2 else m.1) w.2.2) = w.2.1)
    else false

/-! ## Rabin: square roots versus factoring -/

/-- A square-root finder for modulus `N`. -/
structure SqrtAlg (N : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → ZMod N → ZMod N

attribute [instance] SqrtAlg.fintypeΩ SqrtAlg.nonemptyΩ

/-- Square-root advantage: `Pr[A(r ^ 2) ^ 2 = r ^ 2]` for a uniform unit `r`. -/
noncomputable def advSQRT (k : Key) (A : SqrtAlg k.N) : ℝ :=
  prob (fun w : A.Ω × (ZMod k.N)ˣ =>
    (A.run w.1 ((w.2 : ZMod k.N) ^ 2)) ^ 2 = (w.2 : ZMod k.N) ^ 2)

/-- A factoring algorithm for modulus `N`: outputs a candidate factor. -/
structure Fac (N : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  [nonemptyΩ : Nonempty Ω]
  run : Ω → ℕ

attribute [instance] Fac.fintypeΩ Fac.nonemptyΩ

/-- `g` is a nontrivial factor of `n`. -/
def IsNontrivialFactor (n g : ℕ) : Prop := 1 < g ∧ g < n ∧ g ∣ n

/-- Factoring advantage: probability of outputting a nontrivial factor of `N`. -/
noncomputable def advFAC (k : Key) (F : Fac k.N) : ℝ :=
  prob (fun ω : F.Ω => IsNontrivialFactor k.N (F.run ω))

/-- **Rabin's reduction.** Pick a uniform unit `r`, run `A` on `r ^ 2` to get `z`, and output
`gcd(z - r, N)`. -/
def rabinRed {N : ℕ} [NeZero N] (A : SqrtAlg N) : Fac N where
  Ω := A.Ω × (ZMod N)ˣ
  run w := Nat.gcd ((A.run w.1 ((w.2 : ZMod N) ^ 2) - (w.2 : ZMod N)).val) N

/-- Square roots modulo a Blum integer from the factorization: Chinese-remainder
`y ^ ((p + 1) / 4) mod p` and `y ^ ((q + 1) / 4) mod q`. -/
noncomputable def blumSqrt (k : BlumKey) (y : ZMod k.N) : ZMod k.N :=
  (ZMod.chineseRemainder ((Nat.coprime_primes k.hp k.hq).2 k.hpq)).symm
    (red k.p y ^ ((k.p + 1) / 4), red k.q y ^ ((k.q + 1) / 4))

end CityGM


