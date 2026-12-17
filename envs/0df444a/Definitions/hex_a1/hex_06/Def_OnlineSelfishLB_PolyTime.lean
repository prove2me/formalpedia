-- Prove2me | Definitions.hex_a1.hex_06.Def_OnlineSelfishLB_PolyTime
-- name    : OnlineSelfishLB_PolyTime
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:57:15.535493+00:00
-- url     : https://prove2.me/theorems/a1060f3f-dfeb-5b83-9194-fe98f47aa192
-- title:
--   Polynomial-time implementation of an online mechanism on the log-cost rational RAM
-- statement:
--   A family of mechanisms $F_m$ (one per number $m$ of machines) is **implemented in polynomial time** by two programs of the published log-cost rational RAM `BlottoFPTAS.Main.BitRAM` and constants $C,K$ if, for every $m\ge1$ and positive rational reports:
--
--   1. **Arrival program**: on input $\langle m,b,j,p_0..p_j,\text{earlier machines}\rangle$ it halts with probability one, every halting run outputs a machine $i$ and a rational fee, the machine has law $x_{\cdot j}$ of $F_m$ and the fee has mean the fee of $F_m$, and the expected bit cost is at most $C(|\text{input}|+1)^K$.
--   2. **Payment program**: on input $\langle m,b,n,p\rangle$ it halts with probability one, outputs $m$ rational payments with means the payments of $F_m$, in expected bit cost at most $C(|\text{input}|+1)^K$.
--
--   **Formalization Note** The paper names no machine model; the platform precedent is `TIESharp.Supplement.theorem_1_3`. Inputs are self-delimiting binary codes (`encNat`, `encRats`); $m$ is part of the input, so one pair of programs serves every $m$.
-- source:
--   Wang, Xu and Zhang, Online Selfish Load Balancing, arXiv:2412.20711v3, Section 4.3, pp. 16–17; Section B.3, p. 29

import Mathlib
import Definitions.hex_d4.hex_f2.Def_BlottoFPTAS_Main_BitRAM
import Definitions.hex_07.hex_25.Def_OnlineSelfishLB_Mechanism

namespace OnlineSelfishLB

/-!
# Polynomial-time implementation of an online mechanism on the log-cost rational RAM

Wang, Xu and Zhang, *Online Selfish Load Balancing*, arXiv:2412.20711v3, Section 4.3,
pp. 16–17 ("our final mechanism … runs in polynomial time": allocations, job fees and machine
payments are computed in polynomial time); Section B.3, p. 29.

**Formalization Note.**
* The paper names no machine model. The cost model is the published
  `BlottoFPTAS.Main.BitRAM` (log-cost rational RAM with fair coins; bit cost `bitCostE`, `⊤` on a
  non-halting run), as in the platform's `TIESharp.Supplement.theorem_1_3`.
* Inputs are rational reports; `m` is part of the input, so one program serves every `m`.
* **Arrival program** `Pa`: on the arrival of job `j` it reads `arrivalCode m j b pre past` (the
  number of machines, the reported speeds, `j`, the reported sizes of jobs `0, …, j`, the machines
  of jobs `0, …, j−1`) and outputs `encNat i ++ encRat Q`: the machine `i` job `j` is placed on and
  the fee `Q` it is charged. The machine must have law `alloc` and the realized fee mean `fee`
  (risk-neutral agents care only about the expected fee).
* **Payment program** `Pp`: after the last job it reads `paymentCode m n b p` and outputs the
  codes of `m` rational payments whose means are the machine payments `pay`.
* Each run halts with probability one over the fair coins, every halting run outputs a well-formed
  answer, and the expected bit cost is at most `C · (|input| + 1)^K`, with `C, K` independent of
  `m`, `n`, `j` and the reports: polynomial expected time in the input length.
-/

open BlottoFPTAS.Main.BitRAM MeasureTheory

/-- Binary input of the arrival of job `j`: `m`, the `m` reported speeds, `j`, the reported sizes of
jobs `0, …, j`, and the machines of jobs `0, …, j − 1`. -/
def arrivalCode (m j : ℕ) (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m) :
    List Bool :=
  encNat m ++ encRats (List.ofFn b) ++ encNat j ++ encRats (List.ofFn pre) ++
    (List.ofFn past).flatMap (fun i => encNat i.val)

/-- Binary input of the payment phase: `m`, the reported speeds, `n`, the `n` reported sizes. -/
def paymentCode (m n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ) : List Bool :=
  encNat m ++ encRats (List.ofFn b) ++ encNat n ++ encRats (List.ofFn p)

open Classical in
/-- Decode the output of an arrival run as a machine and a rational fee (`none` if it is not the
code `encNat i ++ encRat Q` of such a pair; the code is injective, so the pair is unique). -/
noncomputable def decodeArrival (m : ℕ) (bits : List Bool) : Option (Fin m × ℚ) :=
  if h : ∃ o : Fin m × ℚ, encNat o.1.val ++ encRat o.2 = bits then some (Classical.choose h)
  else none

/-- The realized fee of an arrival run (`0` when the output does not decode). -/
noncomputable def realizedFee (m : ℕ) (bits : List Bool) : ℝ :=
  (decodeArrival m bits).elim 0 (fun o => (o.2 : ℝ))

/-- The realized payment to machine `i` of a payment run (`0` when the output does not decode). -/
noncomputable def realizedPay (m : ℕ) (bits : List Bool) (i : Fin m) : ℝ :=
  (decodeAlloc m bits).elim 0 (fun π => (π i : ℝ))

/-- The mechanism family `F` (one mechanism for each number `m` of machines) is implemented by the
arrival program `Pa` and the payment program `Pp` in expected bit time `C · (|input| + 1)^K` on
positive rational reports, for every `m ≥ 1`. -/
def IsPolyTimeImpl (F : (m : ℕ) → Mechanism m) (Pa Pp : Program) (C K : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ (j : ℕ) (b : Fin m → ℚ) (pre : Fin (j + 1) → ℚ) (past : Fin j → Fin m),
      (∀ i, 0 < b i) → (∀ k, 0 < pre k) →
        (∀ᵐ ω ∂coinTape, Halts Pa (arrivalCode m j b pre past) ω) ∧
        (∀ ω, Halts Pa (arrivalCode m j b pre past) ω →
          (decodeArrival m (output Pa (arrivalCode m j b pre past) ω)).isSome) ∧
        (∀ i : Fin m,
          coinTape {ω | (decodeArrival m (output Pa (arrivalCode m j b pre past) ω)).map
              Prod.fst = some i} =
            ENNReal.ofReal ((F m).alg.alloc (fun i => (b i : ℝ)) j (fun k => (pre k : ℝ)) past i)) ∧
        Integrable (fun ω => realizedFee m (output Pa (arrivalCode m j b pre past) ω)) coinTape ∧
        ∫ ω, realizedFee m (output Pa (arrivalCode m j b pre past) ω) ∂coinTape =
          (F m).fee (fun i => (b i : ℝ)) j (fun k => (pre k : ℝ)) past ∧
        ∫⁻ ω, bitCostE Pa (arrivalCode m j b pre past) ω ∂coinTape ≤
          (C : ENNReal) * (((arrivalCode m j b pre past).length : ENNReal) + 1) ^ K) ∧
    (∀ (n : ℕ) (b : Fin m → ℚ) (p : Fin n → ℚ), (∀ i, 0 < b i) → (∀ j, 0 < p j) →
        (∀ᵐ ω ∂coinTape, Halts Pp (paymentCode m n b p) ω) ∧
        (∀ ω, Halts Pp (paymentCode m n b p) ω →
          (decodeAlloc m (output Pp (paymentCode m n b p) ω)).isSome) ∧
        (∀ i : Fin m,
          Integrable (fun ω => realizedPay m (output Pp (paymentCode m n b p) ω) i) coinTape ∧
          ∫ ω, realizedPay m (output Pp (paymentCode m n b p) ω) i ∂coinTape =
            (F m).pay (fun i => (b i : ℝ)) n (fun j => (p j : ℝ)) i) ∧
        ∫⁻ ω, bitCostE Pp (paymentCode m n b p) ω ∂coinTape ≤
          (C : ENNReal) * (((paymentCode m n b p).length : ENNReal) + 1) ^ K)

end OnlineSelfishLB


