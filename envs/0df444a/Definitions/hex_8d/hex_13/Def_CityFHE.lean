-- Prove2me | Definitions.hex_8d.hex_13.Def_CityFHE
-- name    : CityFHE
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-04T18:38:39.833403+00:00
-- url     : https://prove2.me/theorems/8d134fa4-9d4b-50de-b852-ba931054614f
-- title:
--   Homomorphic encryption, bootstrapping, circular security and leveled FHE
-- statement:
--   Shared model for Gentry's bootstrapping theorem. All probabilities are over uniform coins from finite types, and adversaries are arbitrary functions of finite coins.
--
--   **Circuits.** $\mathrm{Circ}\,n$ is the type of NAND formulas over $n$ input bits; $\mathrm{LCirc}\,n\,d$ is the type of layered NAND circuits of depth exactly $d$. Both come with an evaluation map to $\{0,1\}$.
--
--   **Bit encryption.** A scheme $P$ has key coins $\mathsf{KC}$, encryption coins $\mathsf{RC}$, a public-key map $\mathsf{pk}:\mathsf{KC}\to\mathsf{PK}$ and $\mathsf{enc}:\mathsf{PK}\times\{0,1\}\times\mathsf{RC}\to\mathsf{CT}$. In the $k$-bit IND-CPA game the adversary receives $\mathsf{pk}$, chooses $m_0,m_1\in\{0,1\}^k$, receives the bitwise encryptions of $m_b$ under independent coins and outputs a guess; $\mathrm{Adv}^{\mathrm{cpa},k}_P(A)=|\Pr[1\mid b=0]-\Pr[1\mid b=1]|$. The hybrid reduction $\mathsf{vecRed}(A,i)$ is a one-bit adversary that answers positions $<i$ with $m_1$ and positions $>i$ with $m_0$.
--
--   **Homomorphic schemes.** An HE scheme $E$ has $\ell$-bit secret keys, $\mathsf{keygen}:\mathsf{KC}\to\mathsf{PK}\times\{0,1\}^\ell$, decryption $\mathsf{dec}$, a decryption-circuit map $\mathsf{decC}(c)\in\mathrm{Circ}\,\ell$, and $\mathsf{eval}(\mathsf{pk},C,\vec c)$ for $C\in\mathrm{Circ}\,\ell$ and $\vec c\in\mathsf{CT}^\ell$. $\mathsf{DecCircOK}(E)$ says $\mathsf{decC}(c)$ computes $\mathsf{sk}\mapsto\mathsf{dec}(\mathsf{sk},c)$. The augmented decryption circuit is $\mathsf{augC}(c_1,c_2)=\mathsf{sk}\mapsto\mathrm{NAND}(\mathsf{dec}(\mathsf{sk},c_1),\mathsf{dec}(\mathsf{sk},c_2))$. $\mathsf{EvalOK}(E,\kappa)$ (bootstrappability of the key from coins $\kappa$) says that for every $c_1,c_2$, every $x\in\{0,1\}^\ell$ and every vector of fresh encryptions of $x$, evaluating $\mathsf{augC}(c_1,c_2)$ decrypts to its value on $x$.
--
--   **Circular security.** The distinguisher receives $\mathsf{pk}$ and $\ell$ ciphertexts that encrypt either the bits of $\mathsf{sk}$ or $0^\ell$; $\mathrm{Adv}^{\mathrm{circ}}_E$ is its distinguishing advantage.
--
--   **Bootstrapped scheme** $\mathsf{boot}(E)$: public key $(\mathsf{pk},\mathrm{Enc}_{\mathsf{pk}}(\mathsf{sk}))$; $\mathsf{bootEval}$ evaluates each NAND gate $g(c_1,c_2)$ as $\mathsf{eval}(\mathsf{pk},\mathsf{augC}(c_1,c_2),\mathrm{evk})$.
--
--   **Leveled scheme** $\mathsf{lev}(E,L)$: independent key pairs $0,\dots,L$, evaluation keys $\mathrm{evk}_j=\mathrm{Enc}_{\mathsf{pk}_{j+1}}(\mathsf{sk}_j)$, inputs encrypted under $\mathsf{pk}_0$; $\mathsf{levEval}$ evaluates layer $d+1$ under $\mathsf{pk}_{d+1}$ using $\mathrm{evk}_d$.
--
--   **Fixed black-box reductions**, defined before any scheme or adversary is quantified: $\mathsf{circRed}(A,b)$ (circular distinguisher), $\mathsf{bootRed0}(A)$ ($k$-bit adversary against $E$), $\mathsf{levRed}(A,t,b)$ ($\ell$-bit adversary embedding its challenge key as $\mathsf{pk}_{t+1}$ and its challenge ciphertexts as $\mathrm{evk}_t$), and $\mathsf{levRed0}(A)$ ($k$-bit adversary against $E$).
-- source:
--   C. Gentry, Fully Homomorphic Encryption Using Ideal Lattices, STOC 2009, https://doi.org/10.1145/1536414.1536440 (bootstrappable encryption); C. Gentry, A Fully Homomorphic Encryption Scheme, PhD thesis, Stanford 2009, https://crypto.stanford.edu/craig/craig-thesis.pdf (Chapter 4, bootstrappable encryption)

import Mathlib

/-!
# Bootstrapping, circular security and leveled FHE (Gentry 2009)

* NAND circuits `Circ n` (formulas over `n` input bits) and layered NAND circuits
  `LCirc n d` of depth exactly `d`.
* Bit-encryption schemes `PKE` and their multi-bit IND-CPA game `advCPA`.
* Homomorphic schemes `HE` with an `ℓ`-bit secret key, a decryption circuit `decC`, and an
  evaluation algorithm for circuits on `ℓ` inputs. `augC c₁ c₂` is Gentry's augmented
  decryption circuit `sk ↦ NAND(Dec(sk,c₁), Dec(sk,c₂))`.
* Circular security `advCirc`: distinguish bitwise encryptions of the secret key from
  encryptions of zeros.
* The bootstrapped scheme `boot E` (public key plus `Enc(pk, sk)`) and the leveled scheme
  `lev E L` (`L+1` key pairs, `evk_j = Enc(pk_{j+1}, sk_j)`), their evaluation algorithms,
  and fixed black-box reductions `circRed`, `bootRed0`, `levRed`, `levRed0`, `vecRed`.

All randomness is uniform over finite types; adversaries have finite coin sets.
-/

namespace CityFHE

/-- Probability of an event under the uniform distribution on a finite type
(`0` if the type is empty). -/
noncomputable def prob {Ω : Type*} [Fintype Ω] (E : Ω → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter E).card : ℝ) / (Fintype.card Ω : ℝ)

/-! ## Circuits -/

/-- NAND formulas over `n` input bits. -/
inductive Circ (n : ℕ) : Type
  | inp : Fin n → Circ n
  | nand : Circ n → Circ n → Circ n

/-- Evaluation of a NAND formula. -/
def Circ.eval {n : ℕ} : Circ n → (Fin n → Bool) → Bool
  | .inp i, x => x i
  | .nand a b, x => !(a.eval x && b.eval x)

/-- Layered NAND circuits: every gate of `LCirc n (d+1)` has both inputs in `LCirc n d`. -/
inductive LCirc (n : ℕ) : ℕ → Type
  | inp : Fin n → LCirc n 0
  | nand {d : ℕ} : LCirc n d → LCirc n d → LCirc n (d + 1)

/-- Evaluation of a layered NAND circuit. -/
def LCirc.eval {n : ℕ} : {d : ℕ} → LCirc n d → (Fin n → Bool) → Bool
  | _, .inp i, x => x i
  | _, .nand a b, x => !(a.eval x && b.eval x)

/-! ## Bit encryption and IND-CPA -/

/-- A public-key bit-encryption scheme: key-generation coins `KC`, encryption coins `RC`. -/
structure PKE where
  PK : Type
  CT : Type
  KC : Type
  RC : Type
  [fintypeKC : Fintype KC]
  [fintypeRC : Fintype RC]
  pk : KC → PK
  enc : PK → Bool → RC → CT

attribute [instance] PKE.fintypeKC PKE.fintypeRC

/-- A `k`-bit IND-CPA adversary: from its coins and the public key it picks two `k`-bit
messages, then guesses from the `k` ciphertexts. -/
structure CPAAdv (PK CT : Type) (k : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  choose : Ω → PK → (Fin k → Bool) × (Fin k → Bool)
  guess : Ω → PK → (Fin k → CT) → Bool

attribute [instance] CPAAdv.fintypeΩ

/-- Output of the `k`-bit IND-CPA game with challenge bit `b`: bit `i` of message `m_b` is
encrypted with independent coins `r i`. -/
def cpaOut (P : PKE) (k : ℕ) (A : CPAAdv P.PK P.CT k) (b : Bool)
    (w : A.Ω × P.KC × (Fin k → P.RC)) : Bool :=
  A.guess w.1 (P.pk w.2.1) (fun i =>
    P.enc (P.pk w.2.1) ((if b then (A.choose w.1 (P.pk w.2.1)).2
      else (A.choose w.1 (P.pk w.2.1)).1) i) (w.2.2 i))

/-- IND-CPA advantage `|Pr[A → 1 | b = 0] - Pr[A → 1 | b = 1]|`. -/
noncomputable def advCPA (P : PKE) (k : ℕ) (A : CPAAdv P.PK P.CT k) : ℝ :=
  |prob (fun w => cpaOut P k A false w = true) - prob (fun w => cpaOut P k A true w = true)|

/-- Hybrid reduction from `k`-bit to `1`-bit IND-CPA, embedding the challenge at position
`i`: positions `j < i` encrypt `m₁ j`, positions `j > i` encrypt `m₀ j`. -/
def vecRed (P : PKE) {k : ℕ} (A : CPAAdv P.PK P.CT k) (i : Fin k) : CPAAdv P.PK P.CT 1 where
  Ω := A.Ω × (Fin k → P.RC)
  choose w pk := (fun _ => (A.choose w.1 pk).1 i, fun _ => (A.choose w.1 pk).2 i)
  guess w pk c := A.guess w.1 pk (fun j =>
    if j < i then P.enc pk ((A.choose w.1 pk).2 j) (w.2 j)
    else if j = i then c 0
    else P.enc pk ((A.choose w.1 pk).1 j) (w.2 j))

/-! ## Homomorphic encryption -/

/-- A homomorphic bit-encryption scheme with secret keys in `{0,1}^ℓ`. `decC c` is a
circuit computing `sk ↦ dec sk c`; `eval` evaluates circuits on `ℓ` encrypted inputs. -/
structure HE where
  PK : Type
  CT : Type
  KC : Type
  RC : Type
  ℓ : ℕ
  [fintypeKC : Fintype KC]
  [fintypeRC : Fintype RC]
  keygen : KC → PK × (Fin ℓ → Bool)
  enc : PK → Bool → RC → CT
  dec : (Fin ℓ → Bool) → CT → Bool
  decC : CT → Circ ℓ
  eval : PK → Circ ℓ → (Fin ℓ → CT) → CT

attribute [instance] HE.fintypeKC HE.fintypeRC

/-- The underlying bit-encryption scheme. -/
abbrev HE.toPKE (E : HE) : PKE where
  PK := E.PK
  CT := E.CT
  KC := E.KC
  RC := E.RC
  pk k := (E.keygen k).1
  enc := E.enc

/-- `decC` computes decryption. -/
def DecCircOK (E : HE) : Prop :=
  ∀ (c : E.CT) (s : Fin E.ℓ → Bool), (E.decC c).eval s = E.dec s c

/-- Gentry's augmented decryption circuit `sk ↦ NAND(Dec(sk, c₁), Dec(sk, c₂))`. -/
def augC (E : HE) (c₁ c₂ : E.CT) : Circ E.ℓ := .nand (E.decC c₁) (E.decC c₂)

/-- Bootstrappability for the key pair generated from coins `k`: evaluating any augmented
decryption circuit on fresh encryptions of any `x ∈ {0,1}^ℓ` decrypts to its value on `x`. -/
def EvalOK (E : HE) (k : E.KC) : Prop :=
  ∀ (c₁ c₂ : E.CT) (x : Fin E.ℓ → Bool) (r : Fin E.ℓ → E.RC),
    E.dec (E.keygen k).2
        (E.eval (E.keygen k).1 (augC E c₁ c₂) (fun i => E.enc (E.keygen k).1 (x i) (r i))) =
      (augC E c₁ c₂).eval x

/-! ## Circular security -/

/-- A circular-security distinguisher: sees the public key and `ℓ` ciphertexts. -/
structure CircAdv (PK CT : Type) (ℓ : ℕ) where
  Ω : Type
  [fintypeΩ : Fintype Ω]
  run : Ω → PK → (Fin ℓ → CT) → Bool

attribute [instance] CircAdv.fintypeΩ

/-- Circular-security game: the `ℓ` ciphertexts encrypt the bits of the secret key
(`real = true`) or zeros (`real = false`). -/
def circOut (E : HE) (D : CircAdv E.PK E.CT E.ℓ) (real : Bool)
    (w : D.Ω × E.KC × (Fin E.ℓ → E.RC)) : Bool :=
  D.run w.1 (E.keygen w.2.1).1 (fun i =>
    E.enc (E.keygen w.2.1).1 (if real then (E.keygen w.2.1).2 i else false) (w.2.2 i))

/-- Circular-security advantage. -/
noncomputable def advCirc (E : HE) (D : CircAdv E.PK E.CT E.ℓ) : ℝ :=
  |prob (fun w => circOut E D true w = true) - prob (fun w => circOut E D false w = true)|

/-! ## The bootstrapped scheme -/

/-- Bootstrapped scheme: the public key is `(pk, Enc(pk, sk))`. -/
def boot (E : HE) : PKE where
  PK := E.PK × (Fin E.ℓ → E.CT)
  CT := E.CT
  KC := E.KC × (Fin E.ℓ → E.RC)
  RC := E.RC
  pk k := ((E.keygen k.1).1, fun i => E.enc (E.keygen k.1).1 ((E.keygen k.1).2 i) (k.2 i))
  enc pk b r := E.enc pk.1 b r

/-- Homomorphic evaluation in the bootstrapped scheme: each NAND gate evaluates the augmented
decryption circuit of its two input ciphertexts on the encrypted secret key. -/
def bootEval (E : HE) {n : ℕ} (pk : E.PK × (Fin E.ℓ → E.CT)) :
    Circ n → (Fin n → E.CT) → E.CT
  | .inp i, c => c i
  | .nand a b, c => E.eval pk.1 (augC E (bootEval E pk a c) (bootEval E pk b c)) pk.2

/-- Circular-security reduction for the bootstrapped scheme with challenge bit `b`: the
`ℓ` challenge ciphertexts become the encrypted secret key. -/
def circRed (E : HE) {k : ℕ} (A : CPAAdv (boot E).PK (boot E).CT k) (b : Bool) :
    CircAdv E.PK E.CT E.ℓ where
  Ω := A.Ω × (Fin k → E.RC)
  run w pk evk := A.guess w.1 (pk, evk) (fun i =>
    E.enc pk ((if b then (A.choose w.1 (pk, evk)).2 else (A.choose w.1 (pk, evk)).1) i)
      (w.2 i))

/-- IND-CPA reduction for the bootstrapped scheme once the encrypted key is replaced by
encryptions of zeros. -/
def bootRed0 (E : HE) {k : ℕ} (A : CPAAdv (boot E).PK (boot E).CT k) :
    CPAAdv E.PK E.CT k where
  Ω := A.Ω × (Fin E.ℓ → E.RC)
  choose w pk := A.choose w.1 (pk, fun i => E.enc pk false (w.2 i))
  guess w pk c := A.guess w.1 (pk, fun i => E.enc pk false (w.2 i)) c

/-! ## The leveled scheme -/

/-- Leveled scheme with key pairs `0, …, L`: the public key holds `pk_0, …, pk_L` and
`evk_j = Enc(pk_{j+1}, sk_j)` for `j < L`; messages are encrypted under `pk_0`. -/
def lev (E : HE) (L : ℕ) : PKE where
  PK := (Fin (L + 1) → E.PK) × (Fin L → Fin E.ℓ → E.CT)
  CT := E.CT
  KC := (Fin (L + 1) → E.KC) × (Fin L → Fin E.ℓ → E.RC)
  RC := E.RC
  pk k := (fun j => (E.keygen (k.1 j)).1,
    fun j i => E.enc (E.keygen (k.1 j.succ)).1 ((E.keygen (k.1 j.castSucc)).2 i) (k.2 j i))
  enc pk b r := E.enc (pk.1 0) b r

/-- Leveled evaluation: a gate at level `d + 1 ≤ L` evaluates the augmented decryption circuit
of its level-`d` inputs on `evk_d` under `pk_{d+1}`. (Gates above level `L` are not
supported; the definition returns the left input there.) -/
def levEval (E : HE) {L n : ℕ} (pk : (Fin (L + 1) → E.PK) × (Fin L → Fin E.ℓ → E.CT)) :
    {d : ℕ} → LCirc n d → (Fin n → E.CT) → E.CT
  | _, .inp i, c => c i
  | _, .nand (d := d) a b, c =>
    if h : d < L then
      E.eval (pk.1 ⟨d + 1, by omega⟩) (augC E (levEval E pk a c) (levEval E pk b c))
        (pk.2 ⟨d, h⟩)
    else levEval E pk a c

/-- Public key of the leveled scheme in which `evk_j` is real for `j < t` and encrypts zeros
for `j ≥ t`. Key pair `u` is supplied separately as `pku` (the challenger's key). -/
def levPKHyb (E : HE) (L : ℕ) (u : Fin (L + 1)) (pku : E.PK) (ks : Fin (L + 1) → E.KC)
    (rs : Fin L → Fin E.ℓ → E.RC) (t : ℕ) :
    (Fin (L + 1) → E.PK) × (Fin L → Fin E.ℓ → E.CT) :=
  (Function.update (fun j => (E.keygen (ks j)).1) u pku,
    fun j i => E.enc (Function.update (fun j => (E.keygen (ks j)).1) u pku j.succ)
      (if (j : ℕ) < t then (E.keygen (ks j.castSucc)).2 i else false) (rs j i))

/-- Reduction for level `t`: the challenger's key becomes `pk_{t+1}` and the `ℓ`-bit
challenge (`sk_t` versus zeros) becomes `evk_t`; `evk_j` is real for `j < t` and encrypts
zeros for `j > t`; the adversary's challenge bit is fixed to `b`. -/
def levRed (E : HE) (L : ℕ) {k : ℕ} (A : CPAAdv (lev E L).PK (lev E L).CT k) (t : Fin L)
    (b : Bool) : CPAAdv E.PK E.CT E.ℓ where
  Ω := A.Ω × (Fin (L + 1) → E.KC) × (Fin L → Fin E.ℓ → E.RC) × (Fin k → E.RC)
  choose w _ := ((E.keygen (w.2.1 t.castSucc)).2, fun _ => false)
  guess w pk c :=
    let P : (Fin (L + 1) → E.PK) × (Fin L → Fin E.ℓ → E.CT) :=
      ((levPKHyb E L t.succ pk w.2.1 w.2.2.1 t).1,
        fun j => if j = t then c else (levPKHyb E L t.succ pk w.2.1 w.2.2.1 t).2 j)
    A.guess w.1 P (fun i =>
      E.enc (P.1 0) ((if b then (A.choose w.1 P).2 else (A.choose w.1 P).1) i) (w.2.2.2 i))

/-- Reduction at level `0`: the challenger's key becomes `pk_0` and every `evk_j` encrypts
zeros. -/
def levRed0 (E : HE) (L : ℕ) {k : ℕ} (A : CPAAdv (lev E L).PK (lev E L).CT k) :
    CPAAdv E.PK E.CT k where
  Ω := A.Ω × (Fin (L + 1) → E.KC) × (Fin L → Fin E.ℓ → E.RC)
  choose w pk := A.choose w.1 (levPKHyb E L 0 pk w.2.1 w.2.2 0)
  guess w pk c := A.guess w.1 (levPKHyb E L 0 pk w.2.1 w.2.2 0) c

end CityFHE


