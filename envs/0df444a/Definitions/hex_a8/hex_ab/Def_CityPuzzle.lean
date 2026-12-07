-- Prove2me | Definitions.hex_a8.hex_ab.Def_CityPuzzle
-- name    : CityPuzzle
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T20:56:03.543947+00:00
-- url     : https://prove2.me/theorems/a8ab210c-7d33-5b76-a792-30259b84c63f
-- title:
--   One-way puzzles, Lamport signatures, quantum PRGs and pseudo-encryption (classical-output model)
-- statement:
--   Model of **one-way puzzles** and the primitives they come from, with classical inputs and outputs. Distributions are nonnegative functions on finite sets that sum to $1$. Adversaries (classical or quantum, computationally unbounded) are stochastic kernels from inputs to output distributions.
--
--   - **One-way puzzle** (Khurana–Tomer, STOC 2024; Chung–Goldin–Gray, CRYPTO 2024): a sampler distribution on pairs $(s,k)$ and a verification probability $\mathrm{Ver}(k,s)\in[0,1]$. Correctness is $\mathbb{E}_{(s,k)}\mathrm{Ver}(k,s)$; the advantage of an inverter $A$ is $\mathbb{E}_{(s,k)}\mathbb{E}_{k'\gets A(s)}\mathrm{Ver}(k',s)$.
--   - **Lamport one-time signatures from a puzzle** (one-bit messages): signing key $(s_0,k_0),(s_1,k_1)$, verification key $(s_0,s_1)$, signature of $b$ is $k_b$.
--   - **General one-time signatures**: one-query forgers, with the forged message required to differ from the queried one.
--   - **Generators with classical output** ($\varepsilon$-pseudodeterministic quantum PRGs).
--   - **Symmetric encryption with classical ciphertexts** (pseudo-encryption).
--   - **Fixed reductions:** `lamportInv`, `forgerOfInv`, `prgDist`, `skeDist`.
-- source:
--   Khurana–Tomer, Commitments from Quantum One-Wayness, STOC 2024, https://arxiv.org/abs/2310.11526; Chung–Goldin–Gray, On Central Primitives for Quantum Cryptography with Classical Communication, CRYPTO 2024 (Theorems 15, 17)

import Mathlib

/-!
# One-way puzzles

Model with classical inputs and outputs. All sets are finite types. A probability distribution
on `α` is a function `α → ℝ` that is nonnegative and sums to `1`; a randomized (or quantum)
algorithm with classical input `a` and classical output is a kernel `A : α → β → ℝ`
(`A a` is the output distribution); an acceptance test is a function with values in `[0, 1]`.
Every quantum algorithm with classical input and output induces such a kernel, so the
statements below apply to quantum adversaries. Adversaries are unbounded; computational
statements are bounds against explicit fixed reductions defined here.

* A **one-way puzzle** (Khurana–Tomer, STOC 2024; Chung–Goldin–Gray, CRYPTO 2024) is a sampler,
  a distribution `samp` on puzzle/key pairs `(s, k)`, together with a verification
  `ver k s ∈ [0, 1]` (the probability that key `k` is accepted for puzzle `s`). `correctness`
  is the probability that the sampled key verifies; `puzAdv P A` is the probability that the
  inverter `A`, given `s`, outputs a key that verifies.
* **Lamport one-time signatures from a puzzle** (one-bit messages): the signing key is two
  sampled pairs `(s₀, k₀), (s₁, k₁)`, the verification key is `(s₀, s₁)` and the signature of
  `b` is `k_b`; a forgery `σ` on `!b` is accepted with probability `ver σ s_{!b}`. A forger
  `LForger` outputs, from the verification key, a memory value and the bit `b` it asks to have
  signed, then from its memory and `k_b` a forged signature for `!b`.
* **General one-time signatures** `OTS`: a key distribution `gen` on `(vk, sk)`, a signing kernel
  and a verification test; a one-time forger `Forger` asks for one signature and outputs a
  message/signature pair, which counts only if the message differs from the queried one.
* **Quantum PRGs with classical output** `QPRG`: seed `k ↦` output distribution `out k` on `Y`
  (a pseudodeterministic generator has `out k y ≥ 1 − ε` for some `y`); `prgAdv G D` is the
  advantage of a test `D` in telling `out k` (uniform `k`) from uniform `y`.
* **Pseudo-encryption with classical ciphertexts** `SKE`: randomized encryption kernel and
  decryption kernel; `encAdv E m₀ m₁ D` is the advantage of the test `D` in telling an
  encryption of `m₀` from one of `m₁` under a uniform key.

Fixed reductions: `lamportInv` (Lamport forger ⇒ puzzle inverter), `forgerOfInv` (puzzle
inverter ⇒ one-time forger), `prgDist` (puzzle inverter ⇒ PRG distinguisher) and `skeDist`
(puzzle inverter ⇒ pseudo-encryption distinguisher).
-/

namespace CityPuzzle

open scoped BigOperators

/-- `p` is a probability distribution. -/
def IsDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- Every row of `A` is a probability distribution. -/
def IsKernel {α β : Type*} [Fintype β] (A : α → β → ℝ) : Prop := ∀ a, IsDist (A a)

/-- `v` takes values in `[0, 1]`. -/
def IsProbFn {α : Type*} (v : α → ℝ) : Prop := ∀ a, 0 ≤ v a ∧ v a ≤ 1

/-- Uniform average. -/
noncomputable def avg {α : Type*} [Fintype α] (f : α → ℝ) : ℝ :=
  ((Fintype.card α : ℝ))⁻¹ * ∑ a, f a

/-! ## One-way puzzles -/

/-- A one-way puzzle: sampler distribution on (puzzle, key) and verification probability. -/
structure Puzzle (S K : Type) where
  samp : S × K → ℝ
  ver : K → S → ℝ

/-- The sampler is a distribution and verification is a probability. -/
def Puzzle.IsValid {S K : Type} [Fintype S] [Fintype K] (P : Puzzle S K) : Prop :=
  IsDist P.samp ∧ ∀ k s, 0 ≤ P.ver k s ∧ P.ver k s ≤ 1

/-- Probability that the sampled key verifies for the sampled puzzle. -/
noncomputable def Puzzle.correctness {S K : Type} [Fintype S] [Fintype K] (P : Puzzle S K) : ℝ :=
  ∑ p, P.samp p * P.ver p.2 p.1

/-- Inverting advantage of `A : S → K → ℝ`. -/
noncomputable def puzAdv {S K : Type} [Fintype S] [Fintype K] (P : Puzzle S K)
    (A : S → K → ℝ) : ℝ :=
  ∑ p, P.samp p * ∑ k', A p.1 k' * P.ver k' p.1

/-! ## Lamport one-time signatures from a puzzle -/

/-- The entry of slot `b` of a pair (`false ↦ x`, `true ↦ y`). -/
def slot {α : Type*} (x y : α) (b : Bool) : α := if b then y else x

/-- A one-time forger against the Lamport scheme from a puzzle: from the verification key
`(s₀, s₁)` it samples a memory value and the bit `b` to be signed; from its memory and the
signature `k_b` it samples a forged signature on `!b`. -/
structure LForger (S K : Type) where
  Mem : Type
  [fintypeMem : Fintype Mem]
  q : S × S → Mem × Bool → ℝ
  f : Mem → K → K → ℝ

attribute [instance] LForger.fintypeMem

/-- Both stages are kernels. -/
def LForger.IsValid {S K : Type} [Fintype K] (F : LForger S K) : Prop :=
  IsKernel F.q ∧ ∀ m, IsKernel (F.f m)

/-- Forging probability against the Lamport scheme: keys `(s₀,k₀), (s₁,k₁)` sampled
independently; the forger's signature on `!b` is checked with `ver · s_{!b}`. -/
noncomputable def lamportAdv {S K : Type} [Fintype S] [Fintype K] (P : Puzzle S K)
    (F : LForger S K) : ℝ :=
  ∑ p₀ : S × K, ∑ p₁ : S × K, P.samp p₀ * P.samp p₁ *
    ∑ mb : F.Mem × Bool, F.q (p₀.1, p₁.1) mb *
      ∑ σ, F.f mb.1 (slot p₀.2 p₁.2 mb.2) σ * P.ver σ (slot p₀.1 p₁.1 (!mb.2))

/-- The verification key with `s̃` in slot `β` and the challenge `s` in slot `!β`. -/
def plant {S : Type} (β : Bool) (st s : S) : S × S := if β then (s, st) else (st, s)

/-- Fixed reduction (puzzle ⇒ Lamport OTS): on challenge `s`, pick `β` uniformly, sample
`(s̃, k̃)`, run the forger on `plant β s̃ s`; if it asks for `β`, answer `k̃` and output its
forgery; otherwise output `default`. -/
noncomputable def lamportInv {S K : Type} [Fintype S] [Fintype K] [DecidableEq K] [Inhabited K]
    (P : Puzzle S K) (F : LForger S K) : S → K → ℝ :=
  fun s k' => (1 / 2 : ℝ) * ∑ β : Bool, ∑ pt : S × K, P.samp pt * ∑ m : F.Mem,
    (F.q (plant β pt.1 s) (m, β) * F.f m pt.2 k' +
      F.q (plant β pt.1 s) (m, !β) * (if k' = default then 1 else 0))

/-! ## General one-time signatures and the puzzle they define -/

/-- A signature scheme: key distribution on `(vk, sk)`, signing kernel, verification test. -/
structure OTS (VK SK M Sig : Type) where
  gen : VK × SK → ℝ
  sign : SK → M → Sig → ℝ
  vrfy : VK → M → Sig → ℝ

/-- `gen` is a distribution, each `sign sk m` is a distribution, `vrfy` is a probability. -/
def OTS.IsValid {VK SK M Sig : Type} [Fintype VK] [Fintype SK] [Fintype Sig]
    (O : OTS VK SK M Sig) : Prop :=
  IsDist O.gen ∧ (∀ sk m, IsDist (O.sign sk m)) ∧ ∀ vk m σ, 0 ≤ O.vrfy vk m σ ∧ O.vrfy vk m σ ≤ 1

/-- Correctness averaged over a uniform message. -/
noncomputable def OTS.correctness {VK SK M Sig : Type} [Fintype VK] [Fintype SK] [Fintype M]
    [Fintype Sig] (O : OTS VK SK M Sig) : ℝ :=
  avg (fun m : M => ∑ p, O.gen p * ∑ σ, O.sign p.2 m σ * O.vrfy p.1 m σ)

/-- A one-time forger: from `vk` it samples a memory value and the message to be signed; from
its memory and the signature it samples a message/signature pair. -/
structure Forger (VK M Sig : Type) where
  Mem : Type
  [fintypeMem : Fintype Mem]
  q : VK → Mem × M → ℝ
  f : Mem → Sig → M × Sig → ℝ

attribute [instance] Forger.fintypeMem

/-- Both stages are kernels. -/
def Forger.IsValid {VK M Sig : Type} [Fintype M] [Fintype Sig] (F : Forger VK M Sig) : Prop :=
  IsKernel F.q ∧ ∀ m, IsKernel (F.f m)

/-- One-time forging probability (the forged message must differ from the queried one). -/
noncomputable def forgeAdv {VK SK M Sig : Type} [Fintype VK] [Fintype SK] [Fintype M]
    [DecidableEq M] [Fintype Sig] (O : OTS VK SK M Sig) (F : Forger VK M Sig) : ℝ :=
  ∑ p, O.gen p * ∑ mm : F.Mem × M, F.q p.1 mm * ∑ σ, O.sign p.2 mm.2 σ *
    ∑ ms : M × Sig, F.f mm.1 σ ms * (if ms.1 = mm.2 then 0 else O.vrfy p.1 ms.1 ms.2)

/-- The puzzle of a one-time signature scheme (Chung–Goldin–Gray, Theorem 15): puzzle
`(vk, m)` for a uniform message `m`, key a signature of `m`, verified by `vrfy`. -/
noncomputable def puzzleOfOTS {VK SK M Sig : Type} [Fintype SK] [Fintype M]
    (O : OTS VK SK M Sig) : Puzzle (VK × M) Sig where
  samp p := ((Fintype.card M : ℝ))⁻¹ * ∑ sk, O.gen (p.1.1, sk) * O.sign sk p.1.2 p.2
  ver σ s := O.vrfy s.1 s.2 σ

/-- Fixed reduction (OTS ⇒ puzzle): remember `(vk, m)` for a uniform `m`, ask for a signature
of `other m`, and output `(m, σ*)` with `σ* ← A (vk, m)`. -/
noncomputable def forgerOfInv {VK M Sig : Type} [Fintype VK] [Fintype M] [DecidableEq VK]
    [DecidableEq M] (other : M → M) (A : VK × M → Sig → ℝ) : Forger VK M Sig where
  Mem := VK × M
  q vk mm := if mm.1.1 = vk ∧ mm.2 = other mm.1.2 then ((Fintype.card M : ℝ))⁻¹ else 0
  f mem _ ms := if ms.1 = mem.2 then A mem ms.2 else 0

/-! ## Quantum PRGs with classical output -/

/-- A generator with classical output: seed `k ↦` output distribution `out k`. -/
structure QPRG (K Y : Type) where
  out : K → Y → ℝ

/-- PRG advantage of a test `D : Y → [0,1]`. -/
noncomputable def prgAdv {K Y : Type} [Fintype K] [Fintype Y] (G : QPRG K Y) (D : Y → ℝ) : ℝ :=
  |avg (fun k => ∑ y, G.out k y * D y) - avg D|

/-- The puzzle of a generator: puzzle `y ← G(k)` for uniform `k`, key `k`; a key `k'` is
verified by running `G(k')` once and comparing with `y`. -/
noncomputable def puzzleOfPRG {K Y : Type} [Fintype K] (G : QPRG K Y) : Puzzle Y K where
  samp p := ((Fintype.card K : ℝ))⁻¹ * G.out p.2 p.1
  ver k y := G.out k y

/-- Fixed reduction (PRG ⇒ puzzle): on `y`, run `A y` to get `k'` and accept iff `G(k') = y`. -/
noncomputable def prgDist {K Y : Type} [Fintype K] (G : QPRG K Y) (A : Y → K → ℝ) : Y → ℝ :=
  fun y => ∑ k', A y k' * G.out k' y

/-! ## Pseudo-encryption with classical ciphertexts -/

/-- Symmetric encryption: encryption kernel `enc k m` on ciphertexts, decryption kernel
`dec k c` on messages. -/
structure SKE (K M C : Type) where
  enc : K → M → C → ℝ
  dec : K → C → M → ℝ

/-- Both are kernels. -/
def SKE.IsValid {K M C : Type} [Fintype M] [Fintype C] (E : SKE K M C) : Prop :=
  (∀ k m, IsDist (E.enc k m)) ∧ ∀ k c, IsDist (E.dec k c)

/-- Decryption correctness, averaged over a uniform key and message. -/
noncomputable def SKE.correctness {K M C : Type} [Fintype K] [Fintype M] [Fintype C]
    (E : SKE K M C) : ℝ :=
  avg (fun k : K => avg (fun m : M => ∑ c, E.enc k m c * E.dec k c m))

/-- Advantage of a test `D : C → [0,1]` in telling `Enc(k, m₀)` from `Enc(k, m₁)`. -/
noncomputable def encAdv {K M C : Type} [Fintype K] [Fintype C] (E : SKE K M C) (m₀ m₁ : M)
    (D : C → ℝ) : ℝ :=
  |avg (fun k : K => ∑ c, (E.enc k m₀ c - E.enc k m₁ c) * D c)|

/-- The puzzle of a pseudo-encryption scheme (Khurana–Tomer): puzzle `(m, Enc(k, m))` for
uniform `k, m`, key `k`; a key `k'` is accepted with probability `Pr[Dec(k', c) = m]`. -/
noncomputable def puzzleOfSKE {K M C : Type} [Fintype K] [Fintype M] (E : SKE K M C) :
    Puzzle (M × C) K where
  samp p := ((Fintype.card K : ℝ))⁻¹ * ((Fintype.card M : ℝ))⁻¹ * E.enc p.2 p.1.1 p.1.2
  ver k s := E.dec k s.2 s.1

/-- Fixed reduction (pseudo-encryption ⇒ puzzle): given `m₀` and `c`, run `A (m₀, c)` to get
`k'` and accept with probability `Pr[Dec(k', c) = m₀]`. -/
noncomputable def skeDist {K M C : Type} [Fintype K] (E : SKE K M C) (A : M × C → K → ℝ)
    (m₀ : M) : C → ℝ :=
  fun c => ∑ k', A (m₀, c) k' * E.dec k' c m₀

end CityPuzzle


