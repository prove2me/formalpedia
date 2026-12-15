-- Prove2me | Definitions.hex_e7.hex_a0.Def_NCTBatch095
-- name    : NCTBatch095
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:24:12.176366+00:00
-- url     : https://prove2.me/theorems/e7a0edd3-313c-58bd-b256-d93b6c2b18ed
-- title:
--   Sampling and checking the reduced answers
-- statement:
--   The proof system over a finite field specifies a sampler and an acceptance predicate for the shorter answers. Honest answers are obtained from consistent descriptions of the original strategy and its proof data.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/AnswerReduction/SoundCopy.lean
--   Companion modules in the same revision include MIPRE.Background.AnswerReduction.PcpPresentation, MIPRE.Background.AnswerReduction.Predicate, MIPRE.Background.AnswerReduction.Honest.

import Definitions.hex_a6.hex_09.Def_NCTBatch045
import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_eb.hex_62.Def_NCTBatch027
import Definitions.hex_06.hex_e1.Def_NCTBatch058

/- MIPRE.Background.AnswerReduction.PcpPresentation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The PCP sampler of answer reduction, over `F_q`

Piece AR-3a of `planning/answer-reduction.md`: the typed PCP sampler `Ŝ^pcp` of the paper's
`sec:ar-verifier` (`ld_compiler.tex`, `eq:V-pcp`), as CL presentations over `F_q`.

The ambient space is
`V^pcp = ⊕_{i≤5} (V_{i,pt} ⊕ V_{i,coord} ⊕ V_{i,dir}) ⊕ V_{aux,pt} ⊕ V_{6,coord} ⊕ V_{aux,dir}`,
with coordinates `Coord P` (`10m + 2s + 16` of them, `card_coord`). There are six copies of the
seeded low-degree test on it (`regs`, `regs6`):

* copy `i ≤ 5` is the test in `m` variables on its own three registers;
* copy `6` is the test in `m' = 5m + 5 + s` variables whose point and direction registers are the
  *concatenations* `V_{6,pt} = ⊕_{i≤5} V_{i,pt} ⊕ V_{aux,pt}` and `V_{6,dir}` likewise, with its
  own seed coordinate.

The overlap is the point of the construction: the `i`-th block of the sixth copy's point, in the
block order `SAT.PcpParams.block` of the PCP, is the `i`-th copy's point (`block_ptOf_regs6`).
That is what the answer-reduced decider's consistency subtests compare.

The types are `Fin 6 × LIDT.CL.Ty`, eighteen of them, each presented in three levels (`pres`),
exactly on the whole space (`pres_exactlyOn`), with full evaluation the seeded question of its
copy (`question_eval`).
-/

noncomputable section

namespace MIPRE.AnswerReduction.Pcp

open Finset MIPRE.LIDT MIPRE.LIDT.CL SAT

/-! ## The coordinates -/

/-- The coordinates of `V^pcp`. -/
inductive Coord (P : PcpParams)
  /-- `V_{i,pt}`, `i ≤ 5`. -/
  | pt (i : Fin 5) (j : Fin P.m)
  /-- `V_{i,dir}`, `i ≤ 5`. -/
  | dir (i : Fin 5) (j : Fin P.m)
  /-- `V_{i,coord}`, `i ≤ 6`. -/
  | coord (i : Fin 6)
  /-- `V_{aux,pt}`. -/
  | auxPt (j : Fin (5 + P.s))
  /-- `V_{aux,dir}`. -/
  | auxDir (j : Fin (5 + P.s))
  deriving DecidableEq

namespace Coord

variable (P : PcpParams)

/-- The coordinates as a sum. -/
def equivSum : Coord P ≃ (Fin 5 × Fin P.m) ⊕ (Fin 5 × Fin P.m) ⊕ Fin 6 ⊕ Fin (5 + P.s) ⊕
    Fin (5 + P.s) where
  toFun
    | .pt i j => .inl (i, j)
    | .dir i j => .inr (.inl (i, j))
    | .coord i => .inr (.inr (.inl i))
    | .auxPt j => .inr (.inr (.inr (.inl j)))
    | .auxDir j => .inr (.inr (.inr (.inr j)))
  invFun
    | .inl (i, j) => .pt i j
    | .inr (.inl (i, j)) => .dir i j
    | .inr (.inr (.inl i)) => .coord i
    | .inr (.inr (.inr (.inl j))) => .auxPt j
    | .inr (.inr (.inr (.inr j))) => .auxDir j
  left_inv c := by cases c <;> rfl
  right_inv c := by rcases c with ⟨i, j⟩ | ⟨i, j⟩ | i | j | j <;> rfl

instance : Fintype (Coord P) := Fintype.ofEquiv _ (equivSum P).symm

theorem card_coord : Fintype.card (Coord P) = 10 * P.m + 2 * P.s + 16 := by
  rw [Fintype.card_congr (equivSum P)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

end Coord

/-! ## The six copies -/

variable (P : PcpParams)

/-- The registers of copy `i ≤ 5`. -/
def regs (i : Fin 5) : Regs (Coord P) P.m where
  pt j := .pt i j
  dir j := .dir i j
  coord := .coord i.castSucc
  pt_injective _ _ h := by cases h; rfl
  dir_injective _ _ h := by cases h; rfl
  pt_ne_dir _ _ h := by cases h
  pt_ne_coord _ h := by cases h
  dir_ne_coord _ h := by cases h

/-- The `k`-th coordinate of the concatenated point register `V_{6,pt}`: the `(k mod m)`-th
coordinate of `V_{⌊k/m⌋,pt}` for `k < 5m`, and of `V_{aux,pt}` beyond. -/
def pt6 (k : Fin P.m') : Coord P :=
  if h : (k : ℕ) < 5 * P.m then
    .pt ⟨k / P.m, by
      have hm : 0 < P.m := by omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)⟩ ⟨k % P.m, Nat.mod_lt _ (by omega)⟩
  else .auxPt ⟨k - 5 * P.m, by have := k.isLt; simp only [PcpParams.m'] at this; omega⟩

/-- The `k`-th coordinate of the concatenated direction register `V_{6,dir}`. -/
def dir6 (k : Fin P.m') : Coord P :=
  if h : (k : ℕ) < 5 * P.m then
    .dir ⟨k / P.m, by
      have hm : 0 < P.m := by omega
      exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h)⟩ ⟨k % P.m, Nat.mod_lt _ (by omega)⟩
  else .auxDir ⟨k - 5 * P.m, by have := k.isLt; simp only [PcpParams.m'] at this; omega⟩

theorem pt6_injective : Function.Injective (pt6 P) := by
  intro k k' h
  apply Fin.ext
  by_cases h1 : (k : ℕ) < 5 * P.m <;> by_cases h2 : (k' : ℕ) < 5 * P.m <;>
    simp only [pt6, h1, h2, dite_true, dite_false, reduceCtorEq, Coord.pt.injEq,
      Coord.auxPt.injEq, Fin.mk.injEq] at h
  · rw [← Nat.div_add_mod (k : ℕ) P.m, ← Nat.div_add_mod (k' : ℕ) P.m, h.1, h.2]
  · omega

theorem dir6_injective : Function.Injective (dir6 P) := by
  intro k k' h
  apply Fin.ext
  by_cases h1 : (k : ℕ) < 5 * P.m <;> by_cases h2 : (k' : ℕ) < 5 * P.m <;>
    simp only [dir6, h1, h2, dite_true, dite_false, reduceCtorEq, Coord.dir.injEq,
      Coord.auxDir.injEq, Fin.mk.injEq] at h
  · rw [← Nat.div_add_mod (k : ℕ) P.m, ← Nat.div_add_mod (k' : ℕ) P.m, h.1, h.2]
  · omega

/-- The registers of copy `6`. -/
def regs6 : Regs (Coord P) P.m' where
  pt := pt6 P
  dir := dir6 P
  coord := .coord 5
  pt_injective := pt6_injective P
  dir_injective := dir6_injective P
  pt_ne_dir k k' h := by unfold pt6 dir6 at h; split_ifs at h
  pt_ne_coord k h := by unfold pt6 at h; split_ifs at h
  dir_ne_coord k h := by unfold dir6 at h; split_ifs at h

/-- The `j`-th coordinate of the `i`-th block of `V_{6,pt}` is the `j`-th coordinate of
`V_{i,pt}`. -/
theorem pt6_block (i : Fin 5) (j : Fin P.m) :
    pt6 P ⟨i * P.m + j, by
      have h1 : (i : ℕ) * P.m ≤ 4 * P.m := Nat.mul_le_mul_right _ (Nat.lt_succ_iff.mp i.isLt)
      have h2 : (j : ℕ) < P.m := j.isLt
      simp only [PcpParams.m']
      omega⟩ = .pt i j := by
  have hj : (j : ℕ) < P.m := j.isLt
  have hi : (i : ℕ) < 5 := i.isLt
  have hlt : (i : ℕ) * P.m + j < 5 * P.m := by nlinarith
  have hm : 0 < P.m := by omega
  simp only [pt6, dif_pos hlt]
  congr 1
  · apply Fin.ext
    simp only
    rw [show (i : ℕ) * P.m + j = j + P.m * i by ring, Nat.add_mul_div_left _ _ hm,
      Nat.div_eq_of_lt hj, zero_add]
  · apply Fin.ext
    simp only
    rw [show (i : ℕ) * P.m + j = j + P.m * i by ring, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt hj]

/-- **The overlap**: the `i`-th block of the sixth copy's point, in the PCP's block order, is the
`i`-th copy's point. -/
theorem block_ptOf_regs6 {F : Type*} [Field F] (i : Fin 5) (x : Coord P → F) :
    P.block i ((regs6 P).ptOf x) = (regs P i).ptOf x := by
  funext j
  simp only [PcpParams.block, Regs.ptOf, regs6, regs]
  rw [pt6_block]

/-! ## The eighteen types -/

/-- The PCP types: a copy and a low-degree test type. -/
abbrev PcpTy := Fin 6 × LIDT.CL.Ty

instance : NeZero P.m' := ⟨by simp [PcpParams.m']⟩

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [NeZero P.m]
  {hm : P.m ∣ Fintype.card F} {hm' : P.m' ∣ Fintype.card F} (S : Sel F P.m hm)
  (S' : Sel F P.m' hm')

/-- **The three-level presentation** of the PCP type `t`. -/
def pres (t : PcpTy) : MIPRE.CL.CLFun F (Coord P) 3 :=
  if h : (t.1 : ℕ) < 5 then (regs P ⟨t.1, h⟩).pres S t.2 else (regs6 P).pres S' t.2

theorem pres_exactlyOn (t : PcpTy) :
    (pres P S S' t : MIPRE.CL.CLFun F (Coord P) 3).ExactlyOn univ := by
  unfold pres
  split_ifs
  · exact Regs.pres_exactlyOn _ _ _
  · exact Regs.pres_exactlyOn _ _ _

/-- The question of a PCP type, read off a vector: a question of the `m`-variable test for the
first five copies, of the `m'`-variable test for the sixth. -/
def questionOf (t : PcpTy) (x : Coord P → F) :
    LIDT.CL.Question F P.m ⊕ LIDT.CL.Question F P.m' :=
  if h : (t.1 : ℕ) < 5 then .inl ((regs P ⟨t.1, h⟩).questionOf S t.2 x)
  else .inr ((regs6 P).questionOf S' t.2 x)

/-- **The presentation computes the seeded question** of its copy. -/
theorem question_eval (t : PcpTy) (x : Coord P → F) :
    questionOf P S S' t ((pres P S S' t).eval x)
      = if h : (t.1 : ℕ) < 5 then .inl (((regs P ⟨t.1, h⟩).sampleOf S t.2 x).question hm t.2)
        else .inr (((regs6 P).sampleOf S' t.2 x).question hm' t.2) := by
  unfold questionOf pres
  split_ifs with h
  · rw [Regs.questionOf_eval]
  · rw [Regs.questionOf_eval]

end MIPRE.AnswerReduction.Pcp

end

end

/- MIPRE.Background.AnswerReduction.Predicate -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The answer-reduced decision predicate

Piece AR-3b of `planning/answer-reduction.md`: the decision procedure `D̂^ar` of the paper's
`fig:decider-pcp` (`ld_compiler.tex`), on parsed answers, as a Boolean predicate.

A type of the answer-reduced verifier is a pair `(r, t)` of an oracularization role `r` and a PCP
type `t = (i, τ)`, a copy of the low-degree test and a test type. A question carries, besides the
type, the oracle part `x_Q` (whatever the input sampler's seed space is: a type parameter `X`
here) and the PCP part, a vector of `V^pcp`. An answer is an answer of the copy's low-degree test:
of the `m`-variable test with one codeword for the first five copies, of the `m'`-variable test
with `m' + 6` codewords for the sixth (`Ans`). The oracle answers of the input verifier are never
sent: that is the answer reduction.

The predicate (`accepts`) is the format preamble and then the five steps, each for both players:

1. equal types, equal answers;
2. the oracle's `Point_6` answer against an isolated player `v`'s `Point_v` answer, on the `v`-th
   component (`α'_v = α_v`), `v = 1, 2` for Alice and Bob;
3. an isolated player's own input codeword, on copy `v`: the `m`-variable low-degree test;
4. between two oracles, on copies `3, 4, 5`: the consistency `α_i = α'_i` against copy 6, and the
   individual `m`-variable low-degree test; on copy 6, the simultaneous `m'`-variable test with
   `m' + 6` codewords;
5. the game check: an oracle's `Point_6` answer, with the point, is a PCP view, and the PCP
   verifier (`check`, a parameter here) must accept it.

The format preamble checks every answer, including those no step reads (the paper's round-12
repair to its preamble): each answer must be of its copy's test and of the format its test type
prescribes (`ansFmt`).
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.LIDT MIPRE.LIDT.CL SAT Pcp

variable (P : PcpParams) (F : Type*) [Field F] [Fintype F] [DecidableEq F]

/-- The individual degree bound of the PCP, `d = 7`. -/
abbrev dPcp : ℕ := PcpParams.d

/-- **Answers** of the answer-reduced verifier: an answer of the `m`-variable test with one
codeword (copies `1`–`5`), or of the `m'`-variable test with `m' + 6` codewords (copy `6`). -/
abbrev Ans := CL.Answer F P.m dPcp 1 ⊕ CL.Answer F P.m' dPcp (P.m' + 6)

variable {P F}

/-- The format a test type prescribes, on an answer of any test. -/
def tyFmt {n d ldc : ℕ} : LIDT.CL.Ty → CL.Answer F n d ldc → Bool
  | .point, .values _ => true
  | .aline, .apolys _ => true
  | .dline, .dpolys _ => true
  | _, _ => false

/-- **The format preamble** for one answer: of its copy's test, in its type's format. -/
def ansFmt (t : PcpTy) : Ans P F → Bool
  | .inl a => decide ((t.1 : ℕ) < 5) && tyFmt t.2 a
  | .inr a => decide ((t.1 : ℕ) = 5) && tyFmt t.2 a

/-- The single value of a point answer of copies `1`–`5`, `0` otherwise. -/
def val1 : Ans P F → F
  | .inl (.values a) => a 0
  | _ => 0

/-- The `i`-th component of a `Point_6` answer, `0` otherwise. The first five components are the
`α'_i`, the rest the `β_j` of the constraint polynomials. -/
def val6 (i : Fin (P.m' + 6)) : Ans P F → F
  | .inr (.values a) => a i
  | _ => 0

/-- The point answer of copy 6 as a vector, `0` otherwise: the PCP view's evaluation part. -/
def vals6 : Ans P F → Fin (P.m' + 6) → F
  | .inr (.values a) => a
  | _ => 0

/-- The `m`-variable test's answer, the zero point answer otherwise. -/
def ans1 : Ans P F → CL.Answer F P.m dPcp 1
  | .inl a => a
  | _ => .values 0

/-- The `m'`-variable test's answer, the zero point answer otherwise. -/
def ans6 : Ans P F → CL.Answer F P.m' dPcp (P.m' + 6)
  | .inr a => a
  | _ => .values 0

/-- The index `v - 1` of the input codeword an isolated player's role names: `0` for Alice, `1`
for Bob. -/
def roleIdx : Role → Option (Fin 5)
  | .oracle => none
  | .alice => some 0
  | .bob => some 1

variable [NeZero P.m] {hm : P.m ∣ Fintype.card F} {hm' : P.m' ∣ Fintype.card F}
  (S : Sel F P.m hm) (S' : Sel F P.m' hm')

/-- The `m'`-variable test's question of copy 6 at a vector. -/
def q6 (τ : LIDT.CL.Ty) (x : Coord P → F) : LIDT.CL.Question F P.m' :=
  (((regs6 P).sampleOf S' τ x).question hm' τ)

/-- The `m`-variable test's question of copy `i ≤ 5` at a vector. -/
def q1 (i : Fin 5) (τ : LIDT.CL.Ty) (x : Coord P → F) : LIDT.CL.Question F P.m :=
  (((regs P i).sampleOf S τ x).question hm τ)

variable {X : Type*}

/-- A question of the answer-reduced verifier, decoded: the type, the oracle part and the PCP
vector. -/
abbrev Q (P : PcpParams) (F : Type*) (X : Type*) := (Role × PcpTy) × X × (Coord P → F)

/-- **One side of the five steps**, for the player asked `p` and answering `a`, against the other
player asked `q` and answering `b`. `check x z α` is the PCP verifier's decision on the view
`(z, α)` for the input question pair read off the oracle part `x`. -/
def side (check : X → (Fin P.m' → F) → (Fin (P.m' + 6) → F) → Bool)
    (p q : Q P F X) (a b : Ans P F) : Bool :=
  let r := p.1.1; let i := p.1.2.1; let τ := p.1.2.2
  let r' := q.1.1; let i' := q.1.2.1; let τ' := q.1.2.2
  -- step 2: the oracle's `Point_6` against an isolated player's `Point_v`
  (match r, roleIdx r' with
    | .oracle, some v =>
      if (i : ℕ) = 5 ∧ τ = .point ∧ (i' : ℕ) = v ∧ τ' = .point then
        decide (val6 ⟨v, by have := v.isLt; omega⟩ a = val1 b)
      else true
    | _, _ => true) &&
  -- step 3: an isolated player's input codeword
  (match roleIdx r, roleIdx r' with
    | some v, some v' =>
      if v = v' ∧ (i : ℕ) = v ∧ (i' : ℕ) = v ∧ τ = .point ∧ τ' ≠ .point then
        CL.accepts hm (q1 S v τ p.2.2) (q1 S v τ' q.2.2) (ans1 a) (ans1 b)
      else true
    | _, _ => true) &&
  -- step 4: between two oracles
  (if r = .oracle ∧ r' = .oracle then
    (if h : 2 ≤ (i : ℕ) ∧ (i : ℕ) < 5 ∧ τ = .point ∧ (i' : ℕ) = 5 ∧ τ' = .point then
      decide (val1 a = val6 ⟨i, by omega⟩ b) else true) &&
    (if h : 2 ≤ (i : ℕ) ∧ (i : ℕ) < 5 ∧ i' = i ∧ τ = .point ∧ τ' ≠ .point then
      CL.accepts hm (q1 S ⟨i, h.2.1⟩ τ p.2.2) (q1 S ⟨i, h.2.1⟩ τ' q.2.2) (ans1 a) (ans1 b)
      else true) &&
    (if (i : ℕ) = 5 ∧ (i' : ℕ) = 5 ∧ τ = .point ∧ τ' ≠ .point then
      CL.accepts hm' (q6 S' τ p.2.2) (q6 S' τ' q.2.2) (ans6 a) (ans6 b)
      else true)
  else true) &&
  -- step 5: the game check
  (if r = .oracle ∧ (i : ℕ) = 5 ∧ τ = .point then
    check p.2.1 ((regs6 P).ptOf p.2.2) (vals6 a)
  else true)

/-- **The answer-reduced decision predicate** (`fig:decider-pcp`): the format preamble, the global
consistency check, and the other four steps for both players. -/
def accepts (check : X → (Fin P.m' → F) → (Fin (P.m' + 6) → F) → Bool)
    (p q : Q P F X) (a b : Ans P F) : Bool :=
  ansFmt p.1.2 a && ansFmt q.1.2 b &&
  (if p.1 = q.1 then decide (a = b) else true) &&
  side S S' check p q a b && side S S' check q p b a

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.Honest -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Honest answers of the answer-reduced verifier

Piece AR-4 of `planning/answer-reduction.md`, the combinatorial half: the decision predicate
`accepts` of `fig:decider-pcp` accepts the honest answers of two players who answer from
polynomial data that is consistent in the ways the five steps check.

A player's data (`HPolys`) is five `m`-variate polynomials `g₁ … g₅`, one for each of the first
five copies of the low-degree test, and `m' + 6` `m'`-variate polynomials `c`, the codewords of the
sixth copy. Its honest answer to a question of type `(i, τ)` (`honestAns`) is the honest answer
(`LIDT.CL.honest`) of `gᵢ`, or of `c` for the sixth copy, to the seeded question the type's
presentation computes. In the paper (`ld_compiler.tex`, the completeness part of `thm:ar`):

* an oracle's data is the PCP proof of its pair of answers: `g₁, g₂` the low-degree encodings of
  the two answers, `g₃ … g₅` the proof's other answer polynomials, and `c` the five `gᵢ` read on
  their blocks of `F^{m'}` followed by the constraint polynomials (`HPolys.Oracle`);
* an isolated player's data has for `g_v` the low-degree encoding of its own answer, `v` its
  role's index, and anything of low degree elsewhere (zero, in AR-4's instance).

`accepts_honest` is the statement: for two questions read off one PCP vector, players whose data
is of individual degree at most `d = 7` (`HPolys.LowDeg`), equal for equal roles, with the oracle's
`g_v` the isolated player `v`'s, and with an oracle's data passing its PCP check at every point,
are accepted.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.LIDT MIPRE.LIDT.CL SAT Pcp

variable {P : PcpParams} {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- **A player's polynomial data**: the answer polynomials of the first five copies, and the
codewords of the sixth. -/
structure HPolys (P : PcpParams) (F : Type*) [Field F] where
  /-- The polynomials of copies `1`–`5`. -/
  g : Fin 5 → MvPolynomial (Fin P.m) F
  /-- The `m' + 6` codewords of copy `6`. -/
  c : Fin (P.m' + 6) → MvPolynomial (Fin P.m') F

namespace HPolys

/-- Every polynomial has individual degree at most `d = 7`. -/
def LowDeg (H : HPolys P F) : Prop :=
  (∀ j i, (H.g j).degreeOf i ≤ dPcp) ∧ ∀ j i, (H.c j).degreeOf i ≤ dPcp

/-- The index `j ≤ 5` of a first-five copy among the sixth copy's codewords. -/
def idx6 (j : Fin 5) : Fin (P.m' + 6) := ⟨j, by have := j.isLt; omega⟩

/-- An oracle's data: the sixth copy's first five codewords are the `gⱼ` read on their blocks,
and every point's evaluations pass the check `chk`. -/
def Oracle (H : HPolys P F) (chk : (Fin P.m' → F) → (Fin (P.m' + 6) → F) → Bool) : Prop :=
  (∀ (j : Fin 5) (z : Fin P.m' → F),
      MvPolynomial.eval z (H.c (idx6 j)) = MvPolynomial.eval (P.block j z) (H.g j)) ∧
    ∀ z, chk z (fun j => MvPolynomial.eval z (H.c j)) = true

end HPolys

variable [NeZero P.m] {hm : P.m ∣ Fintype.card F} {hm' : P.m' ∣ Fintype.card F}
  (S : Sel F P.m hm) (S' : Sel F P.m' hm')

/-- **The honest answer** of a player with data `H` to the question of PCP type `t` read off `y`. -/
def honestAns (H : HPolys P F) (t : PcpTy) (y : Coord P → F) : Ans P F :=
  if h : (t.1 : ℕ) < 5 then
    .inl (LIDT.CL.honest hm (d := dPcp) (fun _ => H.g ⟨t.1, h⟩) (q1 S ⟨t.1, h⟩ t.2 y))
  else .inr (LIDT.CL.honest hm' (d := dPcp) H.c (q6 S' t.2 y))

theorem honestAns_lt (H : HPolys P F) {i : Fin 6} (τ : Ty) (y : Coord P → F)
    (h : (i : ℕ) < 5) : honestAns S S' H (i, τ) y =
      .inl (LIDT.CL.honest hm (d := dPcp) (fun _ => H.g ⟨i, h⟩) (q1 S ⟨i, h⟩ τ y)) := by
  simp [honestAns, h]

theorem honestAns_six (H : HPolys P F) {i : Fin 6} (τ : Ty) (y : Coord P → F)
    (h : (i : ℕ) = 5) : honestAns S S' H (i, τ) y =
      .inr (LIDT.CL.honest hm' (d := dPcp) H.c (q6 S' τ y)) := by
  simp [honestAns, h]

theorem ansFmt_honestAns (H : HPolys P F) (t : PcpTy) (y : Coord P → F) :
    ansFmt t (honestAns S S' H t y) = true := by
  obtain ⟨i, τ⟩ := t
  by_cases h : (i : ℕ) < 5
  · rw [honestAns_lt S S' H τ y h]
    cases τ <;> simp [ansFmt, tyFmt, h, q1, Sample.question, LIDT.CL.honest]
  · have h5 : (i : ℕ) = 5 := by omega
    rw [honestAns_six S S' H τ y h5]
    cases τ <;> simp [ansFmt, tyFmt, h5, q6, Sample.question, LIDT.CL.honest]

/-! ## The questions of one PCP vector -/

omit [NeZero P.m] in
theorem ptOf_point_eval {ι : Type*} [DecidableEq ι] [Fintype ι] {n : ℕ} [NeZero n]
    {hn : n ∣ Fintype.card F} (R : Regs ι n) (Sn : Sel F n hn) (w : ι → F) :
    R.ptOf ((R.pres Sn .point).eval w) = R.ptOf w := by
  have h := Regs.questionOf_eval R Sn .point w
  simp only [Regs.questionOf, Regs.sampleOf, Sample.question, CL.Question.point.injEq] at h
  exact h

theorem pres_lt (w : Coord P → F) {i : Fin 6} (τ : Ty) (h : (i : ℕ) < 5) :
    (pres P S S' (i, τ)).eval w = ((regs P ⟨i, h⟩).pres S τ).eval w := by
  simp [pres, h]

theorem pres_six (w : Coord P → F) {i : Fin 6} (τ : Ty) (h : (i : ℕ) = 5) :
    (pres P S S' (i, τ)).eval w = ((regs6 P).pres S' τ).eval w := by
  simp [pres, h]

/-- The point of copy `v`'s register, in the `Point_v` question. -/
theorem ptOf_regs_point (w : Coord P → F) (v : Fin 5) :
    (regs P v).ptOf ((pres P S S' (v.castSucc, .point)).eval w) = (regs P v).ptOf w := by
  rw [pres_lt S S' w .point (by simp)]
  exact ptOf_point_eval _ _ w

/-- The point of copy `v`'s register, in the `Point_6` question: the `v`-th block. -/
theorem ptOf_regs_point6 (w : Coord P → F) (v : Fin 5) {i : Fin 6} (h : (i : ℕ) = 5) :
    (regs P v).ptOf ((pres P S S' (i, .point)).eval w) = (regs P v).ptOf w := by
  rw [pres_six S S' w .point h, ← block_ptOf_regs6, ptOf_point_eval, block_ptOf_regs6]

theorem q1_eval (w : Coord P → F) (v : Fin 5) (τ : Ty) :
    q1 S v τ ((pres P S S' (v.castSucc, τ)).eval w) =
      ((regs P v).sampleOf S τ w).question hm τ := by
  rw [pres_lt S S' w τ (by simp), q1]
  exact Regs.sampleOf_eval_question _ _ _ _

theorem q6_eval (w : Coord P → F) {i : Fin 6} (τ : Ty) (h : (i : ℕ) = 5) :
    q6 S' τ ((pres P S S' (i, τ)).eval w) = ((regs6 P).sampleOf S' τ w).question hm' τ := by
  rw [pres_six S S' w τ h, q6]
  exact Regs.sampleOf_eval_question _ _ _ _

/-! ## Reading the honest answers -/

theorem val1_honest (H : HPolys P F) (v : Fin 5) (y : Coord P → F) :
    val1 (honestAns S S' H (v.castSucc, .point) y) =
      MvPolynomial.eval ((regs P v).ptOf y) (H.g v) := by
  rw [honestAns_lt S S' H .point y (by simp)]
  rfl

theorem val6_honest (H : HPolys P F) {i : Fin 6} (h : (i : ℕ) = 5) (j : Fin (P.m' + 6))
    (y : Coord P → F) :
    val6 j (honestAns S S' H (i, .point) y) = MvPolynomial.eval ((regs6 P).ptOf y) (H.c j) := by
  rw [honestAns_six S S' H .point y h]
  rfl

theorem vals6_honest (H : HPolys P F) {i : Fin 6} (h : (i : ℕ) = 5) (y : Coord P → F) :
    vals6 (honestAns S S' H (i, .point) y) =
      fun j => MvPolynomial.eval ((regs6 P).ptOf y) (H.c j) := by
  rw [honestAns_six S S' H .point y h]
  rfl

theorem ans1_honest (H : HPolys P F) (v : Fin 5) (τ : Ty) (y : Coord P → F) :
    ans1 (honestAns S S' H (v.castSucc, τ) y) =
      LIDT.CL.honest hm (d := dPcp) (fun _ => H.g v) (q1 S v τ y) := by
  rw [honestAns_lt S S' H τ y (by simp)]
  rfl

theorem ans6_honest (H : HPolys P F) {i : Fin 6} (h : (i : ℕ) = 5) (τ : Ty) (y : Coord P → F) :
    ans6 (honestAns S S' H (i, τ) y) = LIDT.CL.honest hm' (d := dPcp) H.c (q6 S' τ y) := by
  rw [honestAns_six S S' H τ y h]
  rfl

/-- The low-degree test of copy `v ≤ 5` on honest answers to two questions of one PCP vector. -/
theorem accepts_q1_honest {g : MvPolynomial (Fin P.m) F} (hg : ∀ i, g.degreeOf i ≤ dPcp)
    (v : Fin 5) (τ τ' : Ty) (w : Coord P → F) :
    CL.accepts hm (q1 S v τ ((pres P S S' (v.castSucc, τ)).eval w))
      (q1 S v τ' ((pres P S S' (v.castSucc, τ')).eval w))
      (LIDT.CL.honest hm (d := dPcp) (fun _ : Fin 1 => g)
        (q1 S v τ ((pres P S S' (v.castSucc, τ)).eval w)))
      (LIDT.CL.honest hm (d := dPcp) (fun _ : Fin 1 => g)
        (q1 S v τ' ((pres P S S' (v.castSucc, τ')).eval w))) = true := by
  rw [q1_eval, q1_eval]
  exact LIDT.CL.accepts_honest (fun _ => hg) ((regs P v).sampleOf S τ w) τ τ'

/-- The low-degree test of copy `6` on honest answers to two questions of one PCP vector. -/
theorem accepts_q6_honest {c : Fin (P.m' + 6) → MvPolynomial (Fin P.m') F}
    (hc : ∀ j i, (c j).degreeOf i ≤ dPcp) {i i' : Fin 6} (h : (i : ℕ) = 5) (h' : (i' : ℕ) = 5)
    (τ τ' : Ty) (w : Coord P → F) :
    CL.accepts hm' (q6 S' τ ((pres P S S' (i, τ)).eval w))
      (q6 S' τ' ((pres P S S' (i', τ')).eval w))
      (LIDT.CL.honest hm' (d := dPcp) c (q6 S' τ ((pres P S S' (i, τ)).eval w)))
      (LIDT.CL.honest hm' (d := dPcp) c (q6 S' τ' ((pres P S S' (i', τ')).eval w))) = true := by
  rw [q6_eval S S' w τ h, q6_eval S S' w τ' h']
  exact LIDT.CL.accepts_honest hc ((regs6 P).sampleOf S' τ w) τ τ'

/-! ## The five steps -/

variable {X : Type*} (check : X → (Fin P.m' → F) → (Fin (P.m' + 6) → F) → Bool)

/-- **The consistency of two players' data** that the five steps read: equal roles have equal
data, and an isolated player `v`'s `g_v` is an oracle's. -/
structure Consistent (rp rq : Role) (Hp Hq : HPolys P F) : Prop where
  same : rp = rq → Hp = Hq
  orc : ∀ v, rp = .oracle → roleIdx rq = some v → Hq.g v = Hp.g v

theorem roleIdx_injective {r r' : Role} {v : Fin 5} (h : roleIdx r = some v)
    (h' : roleIdx r' = some v) : r = r' := by
  cases r <;> cases r' <;> simp only [roleIdx, Option.some.injEq, reduceCtorEq] at h h' <;>
    first | rfl | (subst h; exact absurd h' (by decide))

/-- Step 2's comparison, or step 4's: an oracle's `Point_6` value on block `v` against a
`Point_v` value of data with the same `g_v`. -/
theorem val6_eq_val1 {chk : (Fin P.m' → F) → (Fin (P.m' + 6) → F) → Bool} (Hp Hq : HPolys P F)
    (ho : Hp.Oracle chk) (v : Fin 5) (hg : Hq.g v = Hp.g v) {i : Fin 6} (h5 : (i : ℕ) = 5)
    (w : Coord P → F) :
    val6 (HPolys.idx6 v) (honestAns S S' Hp (i, .point) ((pres P S S' (i, .point)).eval w)) =
      val1 (honestAns S S' Hq (v.castSucc, .point)
        ((pres P S S' (v.castSucc, .point)).eval w)) := by
  rw [val6_honest S S' Hp h5, val1_honest, ho.1, block_ptOf_regs6, ptOf_regs_point6 S S' w v h5,
    ptOf_regs_point, hg]

theorem side_honest (tp tq : Role × PcpTy) (xp xq : X) (w : Coord P → F) (Hp Hq : HPolys P F)
    (hp : Hp.LowDeg) (hpo : tp.1 = .oracle → Hp.Oracle (check xp))
    (hc : Consistent tp.1 tq.1 Hp Hq) :
    side S S' check (tp, xp, (pres P S S' tp.2).eval w) (tq, xq, (pres P S S' tq.2).eval w)
      (honestAns S S' Hp tp.2 ((pres P S S' tp.2).eval w))
      (honestAns S S' Hq tq.2 ((pres P S S' tq.2).eval w)) = true := by
  obtain ⟨rp, ip, τp⟩ := tp
  obtain ⟨rq, iq, τq⟩ := tq
  simp only [side, Bool.and_eq_true]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · -- step 2
    cases rp
    · cases hv : roleIdx rq with
      | none => rfl
      | some v =>
        simp only
        split_ifs with h
        · obtain ⟨h5, rfl, hi, rfl⟩ := h
          obtain rfl : iq = v.castSucc := Fin.ext hi
          rw [decide_eq_true_eq]
          exact val6_eq_val1 S S' Hp Hq (hpo rfl) v (hc.orc v rfl hv) h5 w
        · rfl
    all_goals cases roleIdx rq <;> rfl
  · -- step 3
    cases hvp : roleIdx rp with
    | none => rfl
    | some v =>
      cases hvq : roleIdx rq with
      | none => rfl
      | some v' =>
        simp only
        split_ifs with h
        · obtain ⟨rfl, hi, hi', rfl, -⟩ := h
          obtain rfl : ip = v.castSucc := Fin.ext hi
          obtain rfl : iq = v.castSucc := Fin.ext hi'
          have hr : rp = rq := roleIdx_injective hvp hvq
          rw [ans1_honest, ans1_honest, ← hc.same hr]
          exact accepts_q1_honest S S' (hp.1 _) _ _ _ w
        · rfl
  · -- step 4
    split
    · rename_i hoo
      obtain ⟨hr, hr'⟩ := hoo
      obtain rfl : Hp = Hq := hc.same (hr.trans hr'.symm)
      simp only [Bool.and_eq_true]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · split
        · rename_i h
          obtain ⟨-, hlt, rfl, h5, rfl⟩ := h
          obtain ⟨v, rfl⟩ : ∃ v : Fin 5, ip = v.castSucc := ⟨⟨ip, hlt⟩, Fin.ext rfl⟩
          rw [decide_eq_true_eq]
          exact (val6_eq_val1 S S' Hp Hp (hpo hr) v rfl h5 w).symm
        · rfl
      · split
        · rename_i h
          obtain ⟨-, hlt, hqi, rfl, -⟩ := h
          obtain ⟨v, hv⟩ : ∃ v : Fin 5, ip = v.castSucc := ⟨⟨ip, hlt⟩, Fin.ext rfl⟩
          subst hv
          subst hqi
          rw [ans1_honest, ans1_honest]
          exact accepts_q1_honest S S' (hp.1 v) v _ _ w
        · rfl
      · split
        · rename_i h
          obtain ⟨h5, h5', rfl, -⟩ := h
          rw [ans6_honest S S' Hp h5, ans6_honest S S' Hp h5']
          exact accepts_q6_honest S S' hp.2 h5 h5' _ _ w
        · rfl
    · rfl
  · -- step 5
    split_ifs with h
    · obtain ⟨hr, h5, rfl⟩ := h
      rw [vals6_honest S S' Hp h5]
      exact (hpo hr).2 _
    · rfl

/-- **The answer-reduced predicate accepts honest answers** to two questions read off one PCP
vector `w`, from data of low degree that is consistent both ways, an oracle's passing its PCP
check. -/
theorem accepts_honestAns (tp tq : Role × PcpTy) (xp xq : X) (w : Coord P → F)
    (Hp Hq : HPolys P F) (hp : Hp.LowDeg) (hq : Hq.LowDeg)
    (hpo : tp.1 = .oracle → Hp.Oracle (check xp)) (hqo : tq.1 = .oracle → Hq.Oracle (check xq))
    (hc : Consistent tp.1 tq.1 Hp Hq) (hc' : Consistent tq.1 tp.1 Hq Hp) :
    accepts S S' check (tp, xp, (pres P S S' tp.2).eval w) (tq, xq, (pres P S S' tq.2).eval w)
      (honestAns S S' Hp tp.2 ((pres P S S' tp.2).eval w))
      (honestAns S S' Hq tq.2 ((pres P S S' tq.2).eval w)) = true := by
  simp only [accepts, Bool.and_eq_true]
  refine ⟨⟨⟨⟨ansFmt_honestAns S S' _ _ _, ansFmt_honestAns S S' _ _ _⟩, ?_⟩,
    side_honest S S' check tp tq xp xq w Hp Hq hp hpo hc⟩,
    side_honest S S' check tq tp xq xp w Hq Hp hq hqo hc'⟩
  split
  · rename_i h
    change tp = tq at h
    subst h
    rw [hc.same rfl, decide_eq_true_eq]
  · rfl

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.SoundCopy -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Soundness of answer reduction: the low-degree test inside the predicate

Piece AR-5b of `planning/answer-reduction.md` (`claim:ar-3`, `claim:ar-4`): on the nine type
pairs of one copy of the low-degree test, at a role pair where the answer-reduced predicate runs
that copy's test, acceptance of the predicate implies acceptance of the seeded CL test on the
questions the copy's presentation computes (`cl_accepts_of_accepts`, `cl_accepts_of_accepts6`).
The copies tested are copy `v` for the isolated player `v` (step 3), copies `3`, `4`, `5` and the
sixth for two oracles (step 4); an oracle's copies `1` and `2` are tested only through the
isolated players.

The CL test's equality subtest on equal types is the predicate's step 1, its format check is the
preamble, and its point-against-line subtests are steps 3 and 4, in either order of the players
(`CL.accepts_comm`).
-/

noncomputable section

namespace MIPRE.LIDT.CL

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d ldc : ℕ} [NeZero m]
  (hm : m ∣ Fintype.card F)

theorem subtests_comm (x y : Question F m) (a b : Answer F m d ldc) :
    subtests hm x y a b = subtests hm y x b a := by
  cases x <;> cases y <;> cases a <;> cases b <;> simp only [subtests] <;>
    first | rfl | exact decide_eq_decide.mpr eq_comm

/-- **The seeded test is symmetric in the two players.** -/
theorem accepts_comm (x y : Question F m) (a b : Answer F m d ldc) :
    accepts hm x y a b = accepts hm y x b a := by
  simp only [accepts, subtests_comm hm x y a b]
  cases x.fmtOk a <;> cases y.fmtOk b <;> rfl

end MIPRE.LIDT.CL

namespace MIPRE.AnswerReduction

open Finset MIPRE.LIDT MIPRE.LIDT.CL SAT Pcp

variable {P : PcpParams} {F : Type*} [Field F] [Fintype F] [DecidableEq F] [NeZero P.m]
  {hm : P.m ∣ Fintype.card F} {hm' : P.m' ∣ Fintype.card F} (S : Sel F P.m hm)
  (S' : Sel F P.m' hm') {X : Type*} (check : X → (Fin P.m' → F) → (Fin (P.m' + 6) → F) → Bool)

/-- The role pairs and copies at which the predicate runs a copy's low-degree test: copy `v` for
the isolated player `v`, copies `3`, `4`, `5` for two oracles. -/
def LDStep (r : Role) (i : Fin 5) : Prop := roleIdx r = some i ∨ (r = .oracle ∧ 2 ≤ (i : ℕ))

theorem fmtOk_of_ansFmt {i : Fin 5} {τ : Ty} {u : Ans P F} (h : ansFmt (i.castSucc, τ) u = true)
    (y : Coord P → F) : (q1 S i τ y).fmtOk (ans1 u) = true := by
  rcases u with a | a
  · cases τ <;> rcases a with _ | _ | _ <;>
      simp_all [ansFmt, tyFmt, q1, Regs.sampleOf, Sample.question, ans1, Question.fmtOk]
  · simp [ansFmt] at h
    omega

omit [NeZero P.m] in
theorem fmtOk_of_ansFmt6 {i : Fin 6} (hi : (i : ℕ) = 5) {τ : Ty} {u : Ans P F}
    (h : ansFmt (i, τ) u = true) (y : Coord P → F) : (q6 S' τ y).fmtOk (ans6 u) = true := by
  rcases u with a | a
  · simp [ansFmt, hi] at h
  · cases τ <;> rcases a with _ | _ | _ <;>
      simp_all [ansFmt, tyFmt, q6, Regs.sampleOf, Sample.question, ans6, Question.fmtOk]

/-- Step 3 or step 4(b), read off one side: a point answer of copy `i` against a line answer of
the same copy, at a role pair where the copy is tested. -/
theorem cl_accepts_of_side {r : Role} {i : Fin 5} (hr : LDStep r i) {τ' : Ty}
    (hτ' : τ' ≠ .point) {x x' : X} {y y' : Coord P → F} {u v : Ans P F}
    (h : side S S' check ((r, (i.castSucc, .point)), x, y) ((r, (i.castSucc, τ')), x', y') u v
      = true) :
    CL.accepts hm (q1 S i .point y) (q1 S i τ' y') (ans1 u) (ans1 v) = true := by
  simp only [side, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, h3⟩, h4⟩, -⟩ := h
  rcases hr with hr | ⟨rfl, h2⟩
  · rw [hr] at h3
    simp only at h3
    rw [if_pos ⟨trivial, by simp, by simp, trivial, hτ'⟩] at h3
    exact h3
  · simp only [true_and, if_true, Bool.and_eq_true] at h4
    obtain ⟨⟨-, h4b⟩, -⟩ := h4
    rw [dif_pos ⟨by simpa using h2, by simp, hτ'⟩] at h4b
    exact h4b

/-- **The copy's test inside the predicate**: on the nine type pairs of copy `i ≤ 5`, at a role pair
where the copy is tested, acceptance of the answer-reduced predicate implies acceptance of the
seeded CL test on the questions the copy's registers carry. -/
theorem cl_accepts_of_accepts {r : Role} {i : Fin 5} (hr : LDStep r i) (τ τ' : Ty) {x x' : X}
    {y y' : Coord P → F} {u v : Ans P F}
    (h : accepts S S' check ((r, (i.castSucc, τ)), x, y) ((r, (i.castSucc, τ')), x', y') u v
      = true) :
    CL.accepts hm (q1 S i τ y) (q1 S i τ' y') (ans1 u) (ans1 v) = true := by
  have h' := h
  simp only [accepts, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨hfu, hfv⟩, heq⟩, hs⟩, hs'⟩ := h'
  have fu := fmtOk_of_ansFmt S hfu y
  have fv := fmtOk_of_ansFmt S hfv y'
  by_cases hττ : τ = τ'
  · subst hττ
    rw [if_pos rfl, decide_eq_true_eq] at heq
    subst heq
    simp only [CL.accepts, fu, fv, Bool.true_and]
    cases τ <;> rcases hua : ans1 u with _ | _ | _ <;>
      simp_all [q1, Regs.sampleOf, Sample.question, subtests, Question.fmtOk]
  · by_cases hp : τ = .point
    · subst hp
      exact cl_accepts_of_side S S' check hr (Ne.symm hττ) hs
    · by_cases hp' : τ' = .point
      · subst hp'
        rw [CL.accepts_comm]
        exact cl_accepts_of_side S S' check hr hp hs'
      · simp only [CL.accepts, fu, fv, Bool.true_and]
        cases τ <;> cases τ' <;> simp_all [q1, Regs.sampleOf, Sample.question, subtests]

/-- Step 4(c), read off one side: the sixth copy's point answer against its line answer, for two
oracles. -/
theorem cl_accepts_of_side6 {i : Fin 6} (hi : (i : ℕ) = 5) {τ' : Ty} (hτ' : τ' ≠ .point)
    {x x' : X} {y y' : Coord P → F} {u v : Ans P F}
    (h : side S S' check ((.oracle, (i, .point)), x, y) ((.oracle, (i, τ')), x', y') u v
      = true) :
    CL.accepts hm' (q6 S' .point y) (q6 S' τ' y') (ans6 u) (ans6 v) = true := by
  simp only [side, Bool.and_eq_true] at h
  obtain ⟨⟨⟨-, -⟩, h4⟩, -⟩ := h
  simp only [true_and, if_true, Bool.and_eq_true] at h4
  obtain ⟨-, h4c⟩ := h4
  rw [if_pos ⟨hi, hi, hτ'⟩] at h4c
  exact h4c

/-- **The sixth copy's test inside the predicate**, for two oracles. -/
theorem cl_accepts_of_accepts6 {i : Fin 6} (hi : (i : ℕ) = 5) (τ τ' : Ty) {x x' : X}
    {y y' : Coord P → F} {u v : Ans P F}
    (h : accepts S S' check ((.oracle, (i, τ)), x, y) ((.oracle, (i, τ')), x', y') u v = true) :
    CL.accepts hm' (q6 S' τ y) (q6 S' τ' y') (ans6 u) (ans6 v) = true := by
  have h' := h
  simp only [accepts, Bool.and_eq_true] at h'
  obtain ⟨⟨⟨⟨hfu, hfv⟩, heq⟩, hs⟩, hs'⟩ := h'
  have fu := fmtOk_of_ansFmt6 S' hi hfu y
  have fv := fmtOk_of_ansFmt6 S' hi hfv y'
  by_cases hττ : τ = τ'
  · subst hττ
    rw [if_pos rfl, decide_eq_true_eq] at heq
    subst heq
    simp only [CL.accepts, fu, fv, Bool.true_and]
    cases τ <;> rcases hua : ans6 u with _ | _ | _ <;>
      simp_all [q6, Regs.sampleOf, Sample.question, subtests, Question.fmtOk]
  · by_cases hp : τ = .point
    · subst hp
      exact cl_accepts_of_side6 S S' check hi (Ne.symm hττ) hs
    · by_cases hp' : τ' = .point
      · subst hp'
        rw [CL.accepts_comm]
        exact cl_accepts_of_side6 S S' check hi hp hs'
      · simp only [CL.accepts, fu, fv, Bool.true_and]
        cases τ <;> cases τ' <;> simp_all [q6, Regs.sampleOf, Sample.question, subtests]

end MIPRE.AnswerReduction

end

end


