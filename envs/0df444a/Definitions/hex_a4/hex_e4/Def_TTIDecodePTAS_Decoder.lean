-- Prove2me | Definitions.hex_a4.hex_e4.Def_TTIDecodePTAS_Decoder
-- name    : TTIDecodePTAS_Decoder
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:00.395584+00:00
-- url     : https://prove2.me/theorems/a4e45653-a5a4-580b-a8fb-f6caf367c477
-- title:
--   Randomized and deterministic approximate decoders as logarithmic-cost RAM programs
-- statement:
--   Decoders are programs of the logarithmic-cost random access machine (one step costs one plus the binary lengths of the addresses and values it touches).
--
--   1. **Input.** Register $0$ holds $L$; the following registers hold the syndrome bits $\sigma_{k,(x,y)}$ in lexicographic order of $(k,x,y)$. A randomized program also receives $R(L)$ uniform random bits in the registers that follow.
--   2. **Output.** In the final memory, registers $2n$ and $2n+1$, $n=(xL+y)q+j$, hold the $x$- and $z$-bit of qubit $j$ at $(x,y)$.
--   3. A program is a **randomized $(1+\varepsilon)$-approximate decoder** with time $T(L)$ and success probability $p$ if, for every $L\ge2$ and every valid syndrome, it halts within logarithmic cost $T(L)$ on every random string, and on at least a fraction $p$ of the $2^{R(L)}$ strings its output is a $(1+\varepsilon)$-approximation.
--   4. It is a **deterministic $(1+\varepsilon)$-approximate decoder** with time $T(L)$ and space $S(L)$ if for every $L\ge2$ and every valid syndrome it halts within logarithmic cost $T(L)$ with a $(1+\varepsilon)$-approximation and uses logarithmic space at most $S(L)$.
--
--   These are the notions in which Theorem 1 is stated.
--
--   **Formalization Note** The machine is the published `MinrankTW` RAM and space is the published `CountingLinExt33.SpaceWithin`. Logarithmic cost differs from a word RAM by factors polylogarithmic in $L$, which the bounds $(\log L)^{O(1/\varepsilon)}$ absorb.
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Theorem 1 p. 5 (PDF 5), proof of Theorem 1 p. 17 (PDF 17)

import Mathlib
import Definitions.hex_43.hex_82.Def_TTIDecodePTAS_Code
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

/-!
# Decoders as programs of the logarithmic-cost RAM

Gu, Wang, Kubica, arXiv:2606.18145, Theorem 1 (p. 5) and the proof of Theorem 1 (p. 17): a
randomized algorithm (time, success probability) and a deterministic one (time, space) for the
minimum-weight decoding problem.

**Formalization Note.**
* Machine: the published deterministic logarithmic-cost RAM `MinrankTW` (registers `ℕ → ℕ`, one
  step costs `1` plus the binary lengths of every address and value it touches); time is the total
  logarithmic cost until halting (`MinrankTW.HaltsWithin`), space is the published
  `CountingLinExt33.SpaceWithin` (registers ever nonzero and the binary lengths of their addresses
  and maximal contents, input registers included).
* Input (`encodeInput`): register `0` holds `L`; then the syndrome bits `σ(k, (x, y))` for
  `k < nGen`, `x < L`, `y < L` in lexicographic order. A randomized program additionally receives
  `R(L)` uniform random bits (`0`/`1`) in the registers that follow; its success probability is the
  fraction of the `2^{R(L)}` bit strings on which it succeeds, and its running time must be within
  the bound on *every* bit string.
* Output (`decodeOutput`): in the final memory, registers `2n` and `2n + 1` hold the `x`- and
  `z`-bit (nonzero = `1`) of qubit `((x, y), j)`, `n = (xL + y)q + j`.
* Success means the decoded error is a `(1 + ε)`-approximation (`IsApprox`): it has the given
  syndrome and weight at most `(1 + ε)|e₀|` for every `e₀` with that syndrome. Syndromes are valid
  (the syndrome of some error), as the paper assumes.
-/

namespace TTIDecodePTAS

open Finset MinrankTW CountingLinExt33

variable (C : TTICode)

/-- The input list: `L`, then the syndrome bits in lexicographic order of `(k, x, y)`. -/
def encodeInput (L : ℕ) (σ : Gen C L → ZMod 2) : List ℕ :=
  L :: (List.finRange C.nGen).flatMap (fun k =>
    (List.range L).flatMap (fun x =>
      (List.range L).map (fun y => (σ (k, ((x : ZMod L), (y : ZMod L)))).val)))

/-- The input list followed by the random bits `ρ`. -/
def encodeInputRand (L : ℕ) (σ : Gen C L → ZMod 2) (R : ℕ) (ρ : Fin R → Bool) : List ℕ :=
  encodeInput C L σ ++ List.ofFn (fun i => if ρ i then 1 else 0)

/-- The error written in the final memory. -/
def decodeOutput (L : ℕ) (mem : ℕ → ℕ) : Err L C.q :=
  fun i =>
    let n := ((i.1.1.val * L + i.1.2.val) * C.q + i.2.val)
    ((if mem (2 * n) = 0 then 0 else 1), (if mem (2 * n + 1) = 0 then 0 else 1))

open Classical in
/-- `prog`, given `R(L)` random bits, is a randomized `(1 + ε)`-approximate decoder running within
logarithmic cost `T(L)` and succeeding with probability at least `p`, for every `L ≥ 2` and every
valid syndrome. -/
def RandDecodesWithin (ε : ℝ) (prog : List Instr) (R : ℕ → ℕ) (T : ℕ → ℝ) (p : ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ e : Err L C.q,
    (∀ ρ : Fin (R L) → Bool,
      HaltsWithin prog (inputMem (encodeInputRand C L (syndrome C e) (R L) ρ)) ⌊T L⌋₊
        (fun _ => True)) ∧
    p * (2 : ℝ) ^ (R L) ≤
      ((univ.filter (fun ρ : Fin (R L) → Bool =>
        HaltsWithin prog (inputMem (encodeInputRand C L (syndrome C e) (R L) ρ)) ⌊T L⌋₊
          (fun mem => IsApprox C (syndrome C e) ε (decodeOutput C L mem)))).card : ℝ)

/-- `prog` is a deterministic `(1 + ε)`-approximate decoder that always succeeds, within
logarithmic cost `T(L)` and logarithmic space `S(L)`, for every `L ≥ 2` and every valid
syndrome. -/
def DetDecodesWithin (ε : ℝ) (prog : List Instr) (T S : ℕ → ℝ) : Prop :=
  ∀ (L : ℕ) [NeZero L], 2 ≤ L → ∀ e : Err L C.q,
    HaltsWithin prog (inputMem (encodeInput C L (syndrome C e))) ⌊T L⌋₊
      (fun mem => IsApprox C (syndrome C e) ε (decodeOutput C L mem)) ∧
    SpaceWithin prog (inputMem (encodeInput C L (syndrome C e))) ⌊S L⌋₊

end TTIDecodePTAS


