-- Prove2me | Definitions.hex_dc.hex_5e.Def_CitySE
-- name    : CitySE
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-06T16:38:02.000581+00:00
-- url     : https://prove2.me/theorems/dc5e9397-e83e-5799-9af7-1876030de175
-- title:
--   Symmetric encryption from PRFs: counter mode, PRF-MAC, Encrypt-and-MAC, MAC-then-Encrypt
-- statement:
--   Builds on the public definition `CityEtM` (uniform probability on finite types, adaptive oracle computations `OComp`, adversaries with finite coin sets, symmetric encryption schemes `SE`, deterministic MACs `MAC`, and the IND-CPA, IND-CCA and single-forgery SUF-CMA games) and adds:
--
--   - **Function families** $F=(K,\mathrm{eval})$ with $\mathrm{eval}:K\times D\to R$, and the PRF advantage
--   $$\mathrm{Adv}^{\mathrm{prf}}_F(A)=\bigl|\Pr_{k}[A^{F_k}=1]-\Pr_{f}[A^{f}=1]\bigr|,$$
--   where $k$ is uniform in $K$ and $f$ is uniform among all functions $D\to R$. The distinguisher makes any number of adaptive queries.
--   - **Randomized counter mode** `ctr N ℓ F` for $F:\mathbb{Z}_N\to R$ with $R$ an additive group: a message $m\in R^\ell$ is encrypted with uniform coins $r\in\mathbb{Z}_N$ as $(r,(m_i+F_k(r+i))_{i<\ell})$.
--   - **The PRF-MAC** `prfMac F`: $\mathrm{tag}_k(m)=F_k(m)$, verified by recomputation.
--   - **Encrypt-and-MAC** `EaM`: $(\mathrm{enc}(k_e,m,r),\mathrm{tag}(k_t,m))$. **MAC-then-Encrypt** `MtE`: $\mathrm{enc}(k_e,e(m,\mathrm{tag}(k_t,m)),r)$ for an encoding $e:X\times T\simeq M$; decryption returns $m$ only if the tag verifies. **`padBit`** appends a bit to each ciphertext that encryption sets to $0$ and decryption ignores.
--   - **Fixed reductions and attacks**, all defined before any scheme or adversary is quantified: `ctrRed` (a PRF distinguisher that simulates the CPA game for counter mode with a fixed challenge bit, querying the oracle at $r_i+j$), `macRed` (runs a forger, logs its tagging queries, and checks a fresh forgery against the oracle), `padRed`, `mteCpaRed`, and the attacks `eamAtk`, `colForger`, `mteAtk`.
-- source:
--   Bellare, Desai, Jokipii, Rogaway, A Concrete Security Treatment of Symmetric Encryption, FOCS 1997, https://cseweb.ucsd.edu/~mihir/papers/sym-enc.html (randomized counter mode, "CTR$"); Bellare, Namprempre, Authenticated Encryption: Relations among Notions and Analysis of the Generic Composition Paradigm, ASIACRYPT 2000, https://eprint.iacr.org/2000/025; Krawczyk, The Order of Encryption and Authentication for Protecting Communications (or: How Secure is SSL?), CRYPTO 2001, https://eprint.iacr.org/2001/045

import Mathlib
import Definitions.hex_67.hex_7a.Def_CityEtM

/-!
# Symmetric encryption and authentication from pseudorandom functions

Builds on the public definition `CityEtM` (uniform probability `prob`, oracle computations
`OComp`, adversaries `OAdv`, schemes `SE` and `MAC`, and the games IND-CPA, IND-CCA and
single-forgery SUF-CMA, together with Encrypt-then-MAC `EtM` and its reductions).

This file adds
* function families `PRF D R` and the PRF advantage `advPRF` against a uniformly random
  function `D → R`;
* randomized counter mode `ctr` (`ℓ` blocks, counters in `ZMod N`) and the PRF-based MAC
  `prfMac`;
* the generic compositions Encrypt-and-MAC `EaM` and MAC-then-Encrypt `MtE`, and the scheme
  transformation `padBit` (append a bit that decryption ignores);
* explicit reductions (`ctrRed`, `macRed`, `padRed`, `mteCpaRed`) and explicit attacks
  (`eamAtk`, `colForger`, `mteAtk`), all fixed in this file before any scheme or adversary.
-/

namespace CitySE

open CityEtM

/-! ## Oracle-computation combinators -/

/-- Sequential composition of oracle computations. -/
def bindC {Q R α β : Type} : OComp Q R α → (α → OComp Q R β) → OComp Q R β
  | .ret a, f => f a
  | .query q k, f => .query q (fun y => bindC (k y) f)

/-- Query the oracle at `xs 0, …, xs (n-1)`, in this order, and return the answers. -/
def queryAll {Q R : Type} : (n : ℕ) → (Fin n → Q) → OComp Q R (Fin n → R)
  | 0, _ => .ret (fun i => i.elim0)
  | n + 1, xs => .query (xs 0) (fun y =>
      bindC (queryAll n (Fin.tail xs)) (fun ys => .ret (Fin.cons y ys)))

/-- Translate the interface of a computation: each query `q` is sent as `f q`, and each
answer `y` is passed back as `g y`. -/
def translate {Q R Q' R' α : Type} (f : Q → Q') (g : R' → R) : OComp Q R α → OComp Q' R' α
  | .ret a => .ret a
  | .query q k => .query (f q) (fun y => translate f g (k (g y)))

/-- Run a computation and record its transcript: the result is paired with the list of
(query, answer) pairs, appended to `L` in order. -/
def logRun {Q R α : Type} : OComp Q R α → List (Q × R) → OComp Q R (α × List (Q × R))
  | .ret a, L => .ret (a, L)
  | .query q k, L => .query q (fun y => logRun (k y) (L ++ [(q, y)]))

/-! ## Pseudorandom functions -/

/-- A keyed function family `D → R` with a finite key space. -/
structure PRF (D R : Type) where
  K : Type
  [fintypeK : Fintype K]
  eval : K → D → R

attribute [instance] PRF.fintypeK

/-- The uniformly random function: the key is the function itself. -/
abbrev randFn (D R : Type) [Fintype D] [DecidableEq D] [Fintype R] : PRF D R where
  K := D → R
  eval f x := f x

/-- Output of a PRF distinguisher with coins `w.1` and oracle `F.eval w.2`. -/
def prfOut {D R : Type} (F : PRF D R) (A : OAdv D R Bool) (w : A.Ω × F.K) : Bool :=
  ((A.comp w.1).run (fun (_ : Unit) x => (F.eval w.2 x, ())) ()).1

/-- PRF advantage: `|Pr[A^{F_k} = 1] - Pr[A^f = 1]|` for a uniform key `k` and a uniformly
random function `f : D → R`. -/
noncomputable def advPRF {D R : Type} [Fintype D] [DecidableEq D] [Fintype R]
    (F : PRF D R) (A : OAdv D R Bool) : ℝ :=
  |prob (fun w => prfOut F A w = true) - prob (fun w => prfOut (randFn D R) A w = true)|

/-! ## Randomized counter mode -/

/-- Randomized counter mode with `ℓ`-block messages over an additive group `R`: encrypt
`m` with coins `r` to `(r, (m i + F_k(r + i))_{i<ℓ})`, counters computed in `ZMod N`. -/
abbrev ctr (N ℓ : ℕ) [NeZero N] {R : Type} [AddCommGroup R] [DecidableEq R]
    (F : PRF (ZMod N) R) : SE where
  K := F.K
  ρ := ZMod N
  M := Fin ℓ → R
  C := ZMod N × (Fin ℓ → R)
  enc k m r := (r, fun i => m i + F.eval k (r + ((i : ℕ) : ZMod N)))
  dec k c := some (fun i => c.2 i - F.eval k (c.1 + ((i : ℕ) : ZMod N)))

/-- Simulation of the IND-CPA game for `ctr` with fixed challenge bit `b`, given the PRF
oracle: the `i`-th left-or-right query (for `i < qE`) uses counter start `r i`, obtains the
pad by querying the oracle at `r i + j` for `j < ℓ`, and returns `(r i, m_b + pad)`;
later queries get `none`. The state `i` counts answered queries. -/
def ctrSim (N ℓ : ℕ) {R : Type} [AddCommGroup R] (qE : ℕ) (r : Fin qE → ZMod N) (b : Bool)
    {α : Type} :
    OComp ((Fin ℓ → R) × (Fin ℓ → R)) (Option (ZMod N × (Fin ℓ → R))) α → ℕ →
      OComp (ZMod N) R α
  | .ret a, _ => .ret a
  | .query mm k, i =>
    if h : i < qE then
      bindC (queryAll ℓ (fun j => r ⟨i, h⟩ + ((j : ℕ) : ZMod N))) (fun pad =>
        ctrSim N ℓ qE r b
          (k (some (r ⟨i, h⟩, fun j => (if b then mm.2 else mm.1) j + pad j))) (i + 1))
    else ctrSim N ℓ qE r b (k none) i

/-- PRF distinguisher from an IND-CPA adversary against `ctr`, for a fixed challenge bit
`b`: sample the adversary's coins and the counter starts, and run `ctrSim`. -/
def ctrRed (N ℓ qE : ℕ) [NeZero N] {R : Type} [AddCommGroup R]
    (A : OAdv ((Fin ℓ → R) × (Fin ℓ → R)) (Option (ZMod N × (Fin ℓ → R))) Bool) (b : Bool) :
    OAdv (ZMod N) R Bool where
  Ω := A.Ω × (Fin qE → ZMod N)
  comp w := ctrSim N ℓ qE w.2 b (A.comp w.1) 0

/-! ## The PRF-based MAC -/

/-- The MAC `tag_k(m) = F_k(m)`, verified by recomputation. -/
abbrev prfMac {D R : Type} [DecidableEq R] (F : PRF D R) : MAC D where
  Kt := F.K
  T := R
  tag := F.eval
  vrfy k m t := decide (F.eval k m = t)

/-- PRF distinguisher from a SUF-CMA forger: run the forger, forwarding its tagging queries
to the oracle and recording the transcript `L`. If the forgery `(m, t)` is not in `L`,
query the oracle at `m` and output `1` iff the answer is `t`; otherwise output `0`. -/
def macRed {D R : Type} [DecidableEq D] [DecidableEq R] (A : OAdv D R (Option (D × R))) :
    OAdv D R Bool where
  Ω := A.Ω
  comp ω := bindC (logRun (A.comp ω) []) (fun res =>
    match res.1 with
    | none => .ret false
    | some mt =>
      if mt ∈ res.2 then .ret false else .query mt.1 (fun y => .ret (decide (y = mt.2))))

/-! ## Encrypt-and-MAC -/

/-- Encrypt-and-MAC: the ciphertext is `(enc(k_e, m, r), tag(k_t, m))`; decryption
decrypts and returns the plaintext iff its tag verifies. -/
abbrev EaM (Sc : SE) (Mac : MAC Sc.M) : SE where
  K := Sc.K × Mac.Kt
  ρ := Sc.ρ
  M := Sc.M
  C := Sc.C × Mac.T
  enc k m r := (Sc.enc k.1 m r, Mac.tag k.2 m)
  dec k ct :=
    match Sc.dec k.1 ct.1 with
    | none => none
    | some m => if Mac.vrfy k.2 m ct.2 then some m else none

/-- IND-CPA attack on Encrypt-and-MAC: query `(m₀, m₀)` and then `(m₀, m₁)`; output `1`
iff the two returned tags differ. -/
def eamAtk (Sc : SE) (Mac : MAC Sc.M) (m₀ m₁ : Sc.M) :
    OAdv ((EaM Sc Mac).M × (EaM Sc Mac).M) (Option (EaM Sc Mac).C) Bool where
  Ω := Unit
  comp _ := .query (m₀, m₀) (fun a => .query (m₀, m₁) (fun a' =>
    .ret (match a, a' with
      | some x, some y => decide (x.2 ≠ y.2)
      | _, _ => false)))

/-- Forger that asks for the tag `t` of `m₀` and outputs `(m₁, t)`. -/
def colForger {X : Type} (Mac : MAC X) (m₀ m₁ : X) : OAdv X Mac.T (Option (X × Mac.T)) where
  Ω := Unit
  comp _ := .query m₀ (fun t => .ret (some (m₁, t)))

/-! ## MAC-then-Encrypt -/

/-- MAC-then-Encrypt: tag the message `m ∈ X` and encrypt the encoding `e (m, tag(k_t, m))`
of the pair. Decryption decrypts, decodes, and returns `m` iff the tag verifies. -/
abbrev MtE (Sc : SE) {X : Type} (Mac : MAC X) (e : X × Mac.T ≃ Sc.M) : SE where
  K := Sc.K × Mac.Kt
  ρ := Sc.ρ
  M := X
  C := Sc.C
  enc k m r := Sc.enc k.1 (e (m, Mac.tag k.2 m)) r
  dec k c :=
    match Sc.dec k.1 c with
    | none => none
    | some y => if Mac.vrfy k.2 (e.symm y).1 (e.symm y).2 then some (e.symm y).1 else none

/-- IND-CPA reduction from MtE to the underlying scheme: sample a MAC key `k_t` and send
each query `(m₀, m₁)` as `(e (m₀, tag m₀), e (m₁, tag m₁))`. -/
def mteCpaRed (Sc : SE) {X : Type} (Mac : MAC X) (e : X × Mac.T ≃ Sc.M)
    (A : OAdv (X × X) (Option Sc.C) Bool) : OAdv (Sc.M × Sc.M) (Option Sc.C) Bool where
  Ω := A.Ω × Mac.Kt
  comp w := translate
    (fun mm : X × X => (e (mm.1, Mac.tag w.2 mm.1), e (mm.2, Mac.tag w.2 mm.2))) id
    (A.comp w.1)

/-- Append a bit to every ciphertext; encryption appends `false` and decryption ignores
the bit. -/
abbrev padBit (Sc : SE) : SE where
  K := Sc.K
  ρ := Sc.ρ
  M := Sc.M
  C := Sc.C × Bool
  enc k m r := (Sc.enc k m r, false)
  dec k c := Sc.dec k c.1

/-- IND-CPA reduction from `padBit Sc` to `Sc`: forward each query and append `false` to
each ciphertext returned. -/
def padRed (Sc : SE) (A : OAdv ((padBit Sc).M × (padBit Sc).M) (Option (padBit Sc).C) Bool) :
    OAdv (Sc.M × Sc.M) (Option Sc.C) Bool where
  Ω := A.Ω
  comp ω := translate id (fun oc => oc.map (fun c => (c, false))) (A.comp ω)

/-- IND-CCA attack on `MtE (padBit Sc) Mac e`: query `(m₀, m₁)` to the left-or-right
oracle, receive `(c, false)`, ask for the decryption of the fresh ciphertext `(c, true)`,
and output `1` iff it decrypts to `m₁`. -/
def mteAtk (Sc : SE) {X : Type} [DecidableEq X] (Mac : MAC X) (e : X × Mac.T ≃ Sc.M)
    (m₀ m₁ : X) :
    OAdv (((MtE (padBit Sc) Mac e).M × (MtE (padBit Sc) Mac e).M) ⊕ (MtE (padBit Sc) Mac e).C)
      (Option (MtE (padBit Sc) Mac e).C ⊕ Option (MtE (padBit Sc) Mac e).M) Bool where
  Ω := Unit
  comp _ := .query (.inl (m₀, m₁)) (fun a =>
    match a with
    | .inl (some c) => .query (.inr (c.1, true)) (fun d =>
        match d with
        | .inr (some m) => .ret (decide (m = m₁))
        | _ => .ret false)
    | _ => .ret false)

end CitySE


