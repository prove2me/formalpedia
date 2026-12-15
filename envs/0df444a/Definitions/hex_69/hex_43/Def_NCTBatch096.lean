-- Prove2me | Definitions.hex_69.hex_43.Def_NCTBatch096
-- name    : NCTBatch096
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:26:16.21134+00:00
-- url     : https://prove2.me/theorems/6943db26-4725-568e-9225-835e6bb8e45d
-- title:
--   The two-player one-round verifier class
-- statement:
--   A polynomial time verifier samples a pair of questions and checks two answers. The class uses perfect completeness and soundness at most one half. This fixes the machine conventions and budgets inherited by the tailored construction.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/HidingTests.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.SourceDescriptionCompiler, MIPRE.Foundations.ClassMIPStar, MIPRE.Foundations.Introspection.SeedSelectorProg, MIPRE.Foundations.Introspection.PauliTwirlDistance.

import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_9b.hex_64.Def_NCTBatch078
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_13.hex_38.Def_NCTSof03
import Definitions.hex_13.hex_79.Def_NCTSof13
import Definitions.hex_7b.hex_30.Def_NCTSof12
import Definitions.hex_b9.hex_2c.Def_NCTSof15
import Definitions.hex_9c.hex_04.Def_NCTBatch082
import Definitions.hex_6e.hex_54.Def_NCTBatch083
import Definitions.hex_df.hex_11.Def_NCTBatch085
import Definitions.hex_10.hex_86.Def_NCTBatch093

/- MIPRE.Foundations.Introspection.SourceDescriptionCompiler -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Uniformly bounded source descriptions for polynomial-time compilers

The compiler accepts arbitrary source descriptions. Each description exceeding
the supplied binary parameter is replaced by a fixed program before compilation.
This leaves every bounded verifier unchanged and gives a uniform polynomial
output-size bound in the parameter, including at zero.
-/

noncomputable section
namespace MIPRE.Introspection.SourceDescriptionCompiler
open Cost Cost.PolyTimeFun Polynomial

abbrev Input := (Prog × Prog) × ℕ

/-- Actual program encoding size, computed in binary after a linear-size count. -/
def programSize : PolyTimeFun Prog ℕ := unaryToBin.comp (encodedSizeU Prog)

@[simp] theorem programSize_apply (p : Prog) : programSize p = esize p := by
  simp [programSize]

/-- Only an oversized description is replaced. The cutoff stays binary. -/
def clampProgram : PolyTimeFun (Prog × ℕ) Prog :=
  ite (leNat.comp ((programSize.comp fst).pair snd)) fst (const Prog.nil)

@[simp] theorem clampProgram_apply (p : Prog) (lam : ℕ) :
    clampProgram (p, lam) = if esize p ≤ lam then p else Prog.nil := by
  simp [clampProgram, PolyTimeFun.ite_apply]

/-- Clamp sampler and decider independently while retaining the parameter. -/
def clamp : PolyTimeFun Input Input :=
  ((clampProgram.comp ((fst.comp fst).pair snd)).pair
    (clampProgram.comp ((snd.comp fst).pair snd))).pair snd

@[simp] theorem clamp_apply (S D : Prog) (lam : ℕ) :
    clamp ((S, D), lam) = ((clampProgram (S, lam), clampProgram (D, lam)), lam) := rfl

theorem clamp_eq_self (S D : Prog) (lam : ℕ)
    (hS : esize S ≤ lam) (hD : esize D ≤ lam) : clamp ((S, D), lam) = ((S, D), lam) := by
  simp [hS, hD]

/-- The verifier's size clause is exactly the preservation premise. -/
theorem clamp_bounded {ℓ lam : ℕ} (V : Verifier ℓ) (hV : V.IsBounded lam) :
    clamp ((V.sampler.prog, V.decider.prog), lam) = ((V.sampler.prog, V.decider.prog), lam) := by
  apply clamp_eq_self
  · exact (le_max_left V.sampler.size V.decider.size).trans hV.2
  · exact (le_max_right V.sampler.size V.decider.size).trans hV.2

theorem clampProgram_size (p : Prog) (lam : ℕ) : esize (clampProgram (p, lam)) ≤ lam + 5 := by
  rw [clampProgram_apply]
  split_ifs with h
  · omega
  · change 5 ≤ lam + 5
    omega

/-- The entire clamped compiler input has size linear in `λ+1`, even at zero. -/
theorem clamp_size (S D : Prog) (lam : ℕ) : esize (clamp ((S, D), lam)) ≤ 13 * (lam + 1) := by
  have hS := clampProgram_size S lam
  have hD := clampProgram_size D lam
  have hn : Nat.size lam ≤ lam := Nat.size_le.mpr Nat.lt_two_pow_self
  have hl := esize_nat_le lam
  rw [clamp_apply, esize_prod, esize_prod]
  omega

variable {β : Type*} [SizedEncoding β]

/-- The final transformation is itself a single polynomial-time function. -/
def compiler (F : PolyTimeFun Input β) : PolyTimeFun Input β := F.comp clamp

/-- The output polynomial uses only the fixed compiler and the parameter. -/
theorem compiler_size_le_eval (F : PolyTimeFun Input β) (S D : Prog) (lam : ℕ) :
    esize (compiler F ((S, D), lam)) ≤ F.timeBound.eval (13 * (lam + 1)) :=
  (F.esize_apply_le _).trans (polynomial_eval_mono F.timeBound (clamp_size S D lam))

/-- A single constant absorbs the compiler's coefficient sum and degree.
There is no lower-bound assumption on the supplied parameter. -/
theorem exists_compiler_size (F : PolyTimeFun Input β) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (S D : Prog) (lam : ℕ),
      esize (compiler F ((S, D), lam)) ≤ C * (lam + 1) ^ C := by
  let d := F.timeBound.natDegree
  let a := ∑ i ∈ Finset.range (d + 1), F.timeBound.coeff i
  let C := a * 13 ^ d + d + 1
  refine ⟨C, by omega, fun S D lam => ?_⟩
  have he : F.timeBound.eval (13 * (lam + 1)) ≤ a * (13 * (lam + 1)) ^ d :=
    polynomial_eval_le_sum_coeff_mul_pow F.timeBound (by omega)
  calc
    esize (compiler F ((S, D), lam)) ≤ F.timeBound.eval (13 * (lam + 1)) :=
      compiler_size_le_eval F S D lam
    _ ≤ a * (13 * (lam + 1)) ^ d := he
    _ = (a * 13 ^ d) * (lam + 1) ^ d := by rw [mul_pow, mul_assoc]
    _ ≤ C * (lam + 1) ^ C := Nat.mul_le_mul (by omega)
      (Nat.pow_le_pow_right (by omega) (by omega))

end MIPRE.Introspection.SourceDescriptionCompiler

end
end

/- MIPRE.Foundations.ClassMIPStar -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The class `MIP*_{1,1/2}(2,1)` as the paper defines it

Blueprint `def:mipstar`, the paper's form (`games.tex`, Definition "`def:mipstar`"): a language
`L` is in the class if there are two machines, a sampler `𝒮` and a decider `𝒟`, such that for
every string `z` there is a finite game `G_z` with

* **efficiency**: `𝒮` on input `z` runs in time `poly(|z|)` and returns a question pair
  distributed as `μ_z`; `𝒟` on input `(z, x, y, a, b)` runs in time `poly(|z|)` and returns
  `D_z(x, y, a, b)`, returning `0` whenever `x, y, a, b` are too long (the paper's footnote);
* **completeness**: `z ∈ L → val*(G_z) = 1`;
* **soundness**: `z ∉ L → val*(G_z) ≤ 1/2`.

`MIPRE.MIPStarComputable` (`ClassMIPStarComputable.lean`) is the *computable* version of this,
with `G_z` an explicit `GameData` computed from `z` with no time bound;
`planning/polytime-halting.md` has why the two are different and what it takes to prove
`RE ⊆` the class below. This file is the class itself.

## The reading

A `PolyVerifier` is a closed sampler program, a closed decider program and one polynomial `P`;
write `B z = P.eval |z|`.

* A randomized machine is a deterministic program with an explicit uniform seed of the length
  of its time bound: the sampler runs on `encode (z, r)` for a seed `r` of length `B z`. The
  question distribution `μ_z` is the pushforward of the uniform seed.
* The decider's time is polynomial in the **total** input length `|z| + |x| + |y| + |a| + |b|`,
  not in `|z|` alone: a program of the ambient model reads a list only by walking it (blueprint,
  the discussion under `def:decider`), so the paper's "`poly(|z|)` even for long inputs" is not
  expressible here. The paper's own device, the footnote's rejection of overlong messages, is
  a separate clause (`Efficient.rejects_long`), and the game `G_z` lives on the strings of
  length at most `B z`, which makes it the paper's finite game.
* The output of the sampler is read as a pair of strings of length at most `B z`; on an
  efficient verifier it always is one (`Efficient.sampler_runs`), and the fallback `([], [])`
  of `PolyVerifier.questions` is never taken. It is there so that `game` is total.

`MIPStar.toComputable` (`ClassMIPStarTab.lean`) is the inclusion in the computable class,
by tabulation, which gives `MIPStar ⊆ RE` from `MIPStarComputable.isRE`.
-/

namespace MIPRE

open MIPRE.Cost Verifier

/-- **A polynomial-time verifier** (`def:mipstar`, the paper's form): a sampler, a decider and
one polynomial time bound. -/
structure PolyVerifier where
  /-- The sampler program; its input is `encode (z, r)` for the input `z` and a seed `r`. -/
  sampler : Prog
  /-- It is closed. -/
  sampler_closed : sampler.WellScoped 1
  /-- The decider program; its input is `encode (z, x, y, a, b)`. -/
  decider : Prog
  /-- It is closed. -/
  decider_closed : decider.WellScoped 1
  /-- The polynomial `P` of the time bounds. -/
  bound : Polynomial ℕ

namespace PolyVerifier

variable (V : PolyVerifier)

/-- The bound `B z = P(|z|)`: the seed length, the sampler's time on `z`, and the length of the
questions and answers of `G_z`. -/
def B (z : BitStr) : ℕ := V.bound.eval z.length

/-- The decider **accepts** `(z, x, y, a, b)`: it halts with output `1`. -/
def Accepts (z x y a b : BitStr) : Prop :=
  ∃ t, V.decider.Runs (encode (z, x, y, a, b)) (encode true) t

open Classical in
/-- The sampler's output on `(z, r)`, if it halts with (the encoding of) a pair of strings. -/
noncomputable def sample? (z r : BitStr) : Option (BitStr × BitStr) :=
  if h : ∃ (p : BitStr × BitStr) (t : ℕ), V.sampler.Runs (encode (z, r)) (encode p) t
  then some h.choose else none

theorem sample?_eq_some_iff (z r : BitStr) (p : BitStr × BitStr) :
    V.sample? z r = some p ↔ ∃ t, V.sampler.Runs (encode (z, r)) (encode p) t := by
  unfold sample?
  split_ifs with h
  · obtain ⟨t, ht⟩ := h.choose_spec
    constructor
    · rintro ⟨rfl⟩
      exact ⟨t, ht⟩
    · rintro ⟨t', ht'⟩
      obtain ⟨he, -⟩ := ht.deterministic ht'
      have := SizedEncoding.decode_encode (α := BitStr × BitStr) h.choose
      rw [he, SizedEncoding.decode_encode] at this
      rw [Option.some.injEq] at this
      rw [this]
  · simp only [false_iff, not_exists]
    exact fun t ht => h ⟨p, t, ht⟩

/-- The empty answer, in the alphabet of length at most `T`. -/
def emptyAnswer (T : ℕ) : Answers T := ⟨[], by simp⟩

/-- The question pair a seed produces: the sampler's output, when it is a pair of strings of
length at most `B z`, and `([], [])` otherwise. -/
noncomputable def questions (z r : BitStr) : Answers (V.B z) × Answers (V.B z) :=
  match V.sample? z r with
  | some p =>
      if h : p.1.length ≤ V.B z ∧ p.2.length ≤ V.B z then (⟨p.1, h.1⟩, ⟨p.2, h.2⟩)
      else (emptyAnswer _, emptyAnswer _)
  | none => (emptyAnswer _, emptyAnswer _)

/-- The sampler, on every seed of length `B z`, halts within cost `P(|z| + |r|)` with a pair
of strings of length at most `B z`. The bound is in the total input length, as the decider's:
a program reads its seed only by walking it, so `B z` itself would leave no time to read a seed
of length `B z`; with `|r| = B z` polynomial in `|z|` the bound is still `poly(|z|)`. This is
the sampler's clause of `Efficient`, which is all the question distribution needs. -/
def SamplerRuns (z : BitStr) : Prop :=
  ∀ r : BitStr, r.length = V.B z →
    ∃ (x y : BitStr) (t : ℕ), t ≤ V.bound.eval (z.length + r.length) ∧
      x.length ≤ V.B z ∧ y.length ≤ V.B z ∧
      V.sampler.Runs (encode (z, r)) (encode (x, y)) t

/-- **Efficiency** on the input `z` (`def:mipstar`, item 1). -/
structure Efficient (z : BitStr) : Prop where
  /-- The sampler's clause (`SamplerRuns`). -/
  sampler_runs : V.SamplerRuns z
  /-- The decider halts within cost `P(|z| + |x| + |y| + |a| + |b|)` on every input. -/
  decider_time : ∀ x y a b : BitStr,
    HaltsWithin V.decider (encode (z, x, y, a, b))
      (V.bound.eval (z.length + x.length + y.length + a.length + b.length))
  /-- The decider rejects whenever one of the four strings is longer than `B z`. -/
  rejects_long : ∀ x y a b : BitStr,
    V.B z < x.length ∨ V.B z < y.length ∨ V.B z < a.length ∨ V.B z < b.length →
      ¬ V.Accepts z x y a b

/-- Under the sampler's clause the sampler's output on a seed of the right length is the
question pair, with no fallback. -/
theorem questions_eq_of_samplerRuns {z : BitStr} (h : V.SamplerRuns z) {r : BitStr}
    (hr : r.length = V.B z) :
    ∃ (x y : BitStr) (t : ℕ), t ≤ V.bound.eval (z.length + r.length) ∧
      V.sampler.Runs (encode (z, r)) (encode (x, y)) t ∧
      (V.questions z r).1.1 = x ∧ (V.questions z r).2.1 = y := by
  obtain ⟨x, y, t, ht, hx, hy, hrun⟩ := h r hr
  refine ⟨x, y, t, ht, hrun, ?_⟩
  have hs : V.sample? z r = some (x, y) := (V.sample?_eq_some_iff z r (x, y)).2 ⟨t, hrun⟩
  simp only [questions, hs, hx, hy, and_self, dite_true]

/-- On an efficient verifier the sampler's output on a seed of the right length is the
question pair, with no fallback. -/
theorem questions_eq_of_efficient {z : BitStr} (h : V.Efficient z) {r : BitStr}
    (hr : r.length = V.B z) :
    ∃ (x y : BitStr) (t : ℕ), t ≤ V.bound.eval (z.length + r.length) ∧
      V.sampler.Runs (encode (z, r)) (encode (x, y)) t ∧
      (V.questions z r).1.1 = x ∧ (V.questions z r).2.1 = y :=
  V.questions_eq_of_samplerRuns h.sampler_runs hr

/-! ## The game `G_z` -/

/-- The number of seeds of length `B z` producing the question pair `(x, y)`. -/
noncomputable def seedCount (z : BitStr) (x y : Answers (V.B z)) : ℕ :=
  ((Data.bitStrsOfLen (V.B z)).filter fun r => decide (V.questions z r = (x, y))).length

/-- Summing a list's fibres over a finite codomain counts the list. -/
theorem sum_length_filter_eq {A : Type*} [Fintype A] [DecidableEq A] (f : BitStr → A × A)
    (l : List BitStr) :
    ∑ x : A, ∑ y : A, (l.filter fun r => decide (f r = (x, y))).length = l.length := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have hstep : ∀ x y : A,
        ((r :: l).filter fun w => decide (f w = (x, y))).length =
          (if f r = (x, y) then 1 else 0) + (l.filter fun w => decide (f w = (x, y))).length := by
      intro x y
      rw [List.filter_cons]
      by_cases h : f r = (x, y)
      · rw [if_pos (by simpa using h), List.length_cons, if_pos h]; omega
      · rw [if_neg (by simpa using h), if_neg h]; omega
    simp only [hstep, Finset.sum_add_distrib, ih, List.length_cons]
    have hone : ∑ x : A, ∑ y : A, (if f r = (x, y) then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (f r).1]
      · rw [Finset.sum_eq_single (f r).2]
        · simp
        · intro b _ hb
          exact if_neg fun h => hb (by rw [h])
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => if_neg fun h => ha (by rw [h])
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    omega

open Classical in
/-- **The game `G_z`** of the verifier on the input `z`: questions and answers are the strings of
length at most `B z`, the question pair is the sampler's output on a uniform seed, and the
decision is the decider's. -/
noncomputable def game (z : BitStr) :
    Game (Answers (V.B z)) (Answers (V.B z)) (Answers (V.B z)) (Answers (V.B z)) where
  μ x y := (V.seedCount z x y : ℝ) / 2 ^ V.B z
  μ_nonneg _ _ := by positivity
  μ_sum_one := by
    simp only [seedCount, ← Finset.sum_div]
    rw [div_eq_one_iff_eq (by positivity)]
    have := sum_length_filter_eq (fun r => V.questions z r) (Data.bitStrsOfLen (V.B z))
    rw [Data.length_bitStrsOfLen] at this
    exact_mod_cast this
  D x y a b := decide (V.Accepts z x.1 y.1 a.1 b.1)

theorem game_μ (z : BitStr) (x y : Answers (V.B z)) :
    (V.game z).μ x y = (V.seedCount z x y : ℝ) / 2 ^ V.B z := rfl

open Classical in
theorem game_D (z : BitStr) (x y a b : Answers (V.B z)) :
    (V.game z).D x y a b = decide (V.Accepts z x.1 y.1 a.1 b.1) := rfl

end PolyVerifier

/-- **`def:mipstar`, the paper's class `MIP*_{1,1/2}(2,1)`.** A language `L` is in it if some
polynomial-time verifier is efficient on every input, and its game has quantum value `1` on
the members of `L` and at most `1/2` off them. -/
def MIPStar (L : Set BitStr) : Prop :=
  ∃ V : PolyVerifier, (∀ z, V.Efficient z) ∧
    ∀ z, (z ∈ L → quantumValue (V.game z) = 1) ∧
      (z ∉ L → quantumValue (V.game z) ≤ 1 / 2)

end MIPRE

end

/- MIPRE.Foundations.Introspection.SeedSelectorProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The executable seed enumeration for Pauli sampling

Field elements are numbered by their canonical little-endian bit strings.
For `m = 2^j` and a field of size `2^k`, the selector keeps the highest `j`
bits. This is the paper's equal-block selector for this explicit enumeration;
it does not identify the enumeration with `Fintype.equivFin`.
-/

noncomputable section
namespace MIPRE.Introspection.SeedProgram
open Cost Cost.PolyTimeFun SAT

def fieldIndex {k : ℕ} (E : BinField k) (a : E.carrier) : Fin (2 ^ k) :=
  ⟨bitsVal (E.toBits a), by simpa only [E.length_toBits] using SAT.bitsVal_lt (E.toBits a)⟩

theorem fieldIndex_injective {k : ℕ} (E : BinField k) : Function.Injective (fieldIndex E) := by
  intro a b h
  have he : E.toBits a = E.toBits b :=
    SAT.bitsVal_injective (by rw [E.length_toBits, E.length_toBits]) (congrArg Fin.val h)
  have hd := congrArg E.ofBits he
  simpa only [E.ofBits_toBits] using hd

/-- A genuine field enumeration, with forward direction given by canonical
binary rank. Only its inverse uses finite choice. -/
def fieldEnumeration {k : ℕ} (E : BinField k) : E.carrier ≃ Fin (2 ^ k) :=
  Equiv.ofBijective (fieldIndex E)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fieldIndex_injective E, by simp only [Fintype.card_fin, E.card_carrier]⟩)

def selector {k : ℕ} (E : BinField k) (j : ℕ) (hj : j ≤ k) (a : E.carrier) : Fin (2 ^ j) :=
  ⟨(fieldIndex E a).val / 2 ^ (k - j), Nat.div_lt_of_lt_mul (by
    rw [← pow_add, Nat.sub_add_cancel hj]
    exact (fieldIndex E a).isLt)⟩

theorem bitsVal_drop (l : BitStr) (n : ℕ) :
    bitsVal (l.drop n) = bitsVal l / 2 ^ n := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons b l =>
      rw [List.drop_succ_cons, ih, SAT.bitsVal_cons', pow_succ,
        Nat.mul_comm (2 ^ n) 2, ← Nat.div_div_eq_div_mul]
      have h : (2 * bitsVal l + b.toNat) / 2 = bitsVal l := by
        cases b
        · simp
        · simp only [Bool.toNat_true]; omega
      rw [h]

/-- The exact connection between the equal-block selector and its bit scan. -/
theorem selector_eq_bits {k : ℕ} (E : BinField k) (j : ℕ) (hj : j ≤ k) (a : E.carrier) :
    (selector E j hj a).val = bitsVal ((E.toBits a).drop (k - j)) := by
  rw [bitsVal_drop]
  rfl

def seedCoordinates {k : ℕ} (E : BinField k) (j : ℕ) (hj : j ≤ k) :
    E.carrier ≃ Fin (2 ^ j) × Fin (2 ^ (k - j)) :=
  ((fieldEnumeration E).trans (finCongr (by rw [← pow_add, Nat.add_sub_of_le hj]))).trans
    finProdFinEquiv.symm

theorem seedCoordinates_fst {k : ℕ} (E : BinField k) (j : ℕ) (hj : j ≤ k) (a : E.carrier) :
    (seedCoordinates E j hj a).1 = selector E j hj a := by
  apply Fin.ext
  rfl

/-- Every direction index occurs exactly `2^(k-j)` times. -/
theorem card_selector_fiber {k : ℕ} (E : BinField k) (j : ℕ) (hj : j ≤ k) (i : Fin (2 ^ j)) :
    Fintype.card {a : E.carrier // selector E j hj a = i} = 2 ^ (k - j) := by
  let e := seedCoordinates E j hj
  let f : {a : E.carrier // selector E j hj a = i} ≃ Fin (2 ^ (k - j)) :=
    { toFun := fun a => (e a.val).2
      invFun := fun r => ⟨e.symm (i, r), by
        rw [← seedCoordinates_fst]
        exact congrArg Prod.fst (e.apply_symm_apply (i, r))⟩
      left_inv := fun a => by
        apply Subtype.ext
        apply e.injective
        rw [e.apply_symm_apply]
        apply Prod.ext
        · exact a.property.symm.trans (seedCoordinates_fst E j hj a.val).symm
        · rfl
      right_inv := fun r => congrArg Prod.snd (e.apply_symm_apply (i, r)) }
  rw [Fintype.card_congr f, Fintype.card_fin]

/-- `k`, `j`, and the raw seed are supplied explicitly. The computation never
constructs a unary representation of the field size. -/
def selectorProg : PolyTimeFun (Unary × Unary × BitStr) ℕ :=
  bitsValue.comp (drop.comp ((snd.comp snd).pair
    (drop.comp (fst.pair (fst.comp snd)))))

theorem selectorProg_apply (k j : Unary) (s : BitStr) :
    selectorProg (k, j, s) = bitsVal (s.drop (k.length - j.length)) := by
  change bitsVal (s.drop (k.drop j.length).length) = _
  rw [List.length_drop]

theorem selectorProg_correct {k : ℕ} (E : BinField k) (j : ℕ) (hj : j ≤ k) (a : E.carrier) :
    selectorProg (unary k, unary j, E.toBits a) = (selector E j hj a).val := by
  rw [selectorProg_apply, length_unary, length_unary, selector_eq_bits]

theorem selectorProg_runs (x : Unary × Unary × BitStr) :
    ∃ r ≤ selectorProg.timeBound.eval (esize x),
      selectorProg.code.Runs (encode x) (encode (selectorProg x)) r :=
  selectorProg.computes x

end MIPRE.Introspection.SeedProgram
end

end

/- MIPRE.Foundations.Introspection.PauliTwirlDistance -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Approximate Pauli mixing with explicit constants

In the register model (Phase 4 of `planning/mipco-track.md`): the EPR state on the sampled register
adjoined to an ancillary model `Ξ` (`Ξ.reg (Fin n → F)`), with register Paulis `smulKron 1 (wZ v)`
and `smulKron 1 (wX v)`; the Parseval transfers hold on any model whose first player's algebra
carries the register.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Weyl Classical

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  {n : ℕ} {A : Type*} [Fintype A]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]

omit [StarModule ℂ ℬ] in
theorem star_smulKron_one_wZ (v : Fin n → F) :
    star (smulKron (1 : 𝒜) (wZ v)) = smulKron 1 (wZ v) := by
  rw [star_smulKron, star_one, wZ_conjTranspose]

omit [StarModule ℂ ℬ] in
theorem star_smulKron_one_wX {R : Type*} [Ring R] [StarRing R] [Algebra ℂ R] [StarModule ℂ R]
    (v : Fin n → F) : star (smulKron (1 : R) (wX v)) = smulKron 1 (wX v) := by
  rw [star_smulKron, star_one, wX_conjTranspose]

omit [StarModule ℂ ℬ] in
/-- The concrete `Z` dephasing is the uniform unitary twirl. -/
theorem dephaseZ_eq_unitaryTwirl (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    dephaseZ M = unitaryTwirl (fun _ : Fin n → F => (Fintype.card (Fin n → F) : ℝ)⁻¹)
      (fun v => smulKron 1 (wZ v)) M := by
  simp only [dephaseZ, unitaryTwirl, ← Finset.smul_sum, star_smulKron_one_wZ,
    Complex.ofReal_inv, Complex.ofReal_natCast]

omit [StarModule ℂ ℬ] in
/-- The concrete kernel averaging is the uniform `X` twirl. -/
theorem averageX_eq_unitaryTwirl (S : Submodule F (Fin n → F))
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    averageX S M = unitaryTwirl (fun _ : S => (Fintype.card S : ℝ)⁻¹)
      (fun v => smulKron 1 (wX v.1)) M := by
  simp only [averageX, unitaryTwirl, ← Finset.smul_sum, star_smulKron_one_wX,
    Complex.ofReal_inv, Complex.ofReal_natCast]

theorem smulKron_one_mul_self {R : Type*} [Ring R] [Algebra ℂ R] {P : Matrix (Fin n → F) (Fin n → F) ℂ}
    (hP : P * P = 1) : smulKron (1 : R) P * smulKron 1 P = 1 := by
  rw [smulKron_mul, one_mul, hP, smulKron_one_one]

/-- Twirling by all `Z` operators and kernel `X` operators costs four times each commutator
error. -/
theorem pauli_twirl_dist_le [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : POVMIn A (Matrix (Fin n → F) (Fin n → F) 𝒜)) :
    (∑ a, (Ξ.reg (Fin n → F)).stateSqNorm (averageX L.ker (dephaseZ (M.op a)) - M.op a)) ≤
      4 * ((Fintype.card (Fin n → F) : ℝ)⁻¹ * ∑ v : Fin n → F, ∑ a,
        (Ξ.reg (Fin n → F)).stateSqNorm
          (M.op a * smulKron 1 (wZ v) - smulKron 1 (wZ v) * M.op a)) +
      4 * ((Fintype.card L.ker : ℝ)⁻¹ * ∑ v : L.ker, ∑ a,
        (Ξ.reg (Fin n → F)).stateSqNorm
          (M.op a * smulKron 1 (wX v.1) - smulKron 1 (wX v.1) * M.op a)) := by
  have h := composed_twirl_dist_le (Ξ.reg (Fin n → F))
    (fun _ : Fin n → F => (Fintype.card (Fin n → F) : ℝ)⁻¹)
    (fun _ : L.ker => (Fintype.card L.ker : ℝ)⁻¹)
    (by intros; positivity) (by intros; positivity)
    (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
    (by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)) M
    (fun v => smulKron 1 (wZ v)) (fun v : L.ker => smulKron 1 (wX v.1))
    (fun v : L.ker => smulKron (1 : ℬ) (wX v.1))
    (fun v => star_smulKron_one_wZ v)
    (fun v => smulKron_one_mul_self (wZ_mul_self v))
    (fun v => star_smulKron_one_wX v.1)
    (fun v => smulKron_one_mul_self (wX_mul_self v.1))
    (fun v => by rw [star_smulKron_one_wX, smulKron_one_mul_self (wX_mul_self v.1)])
    (fun v => reg_wX_mirror Ξ v.1)
  simpa only [← dephaseZ_eq_unitaryTwirl, ← averageX_eq_unitaryTwirl, ← Finset.mul_sum] using h

omit [StarModule ℂ 𝒜] [StarModule ℂ ℬ] in
/-- Fine `Z` readouts transfer to the uniform full-register Pauli error. -/
theorem fine_commutator_parseval
    (Ψ : BipartiteModel 𝒞 (Matrix (Fin n → F) (Fin n → F) 𝒜) ℬ)
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (∑ y : Fin n → F, Ψ.stateSqNorm
      (M * smulKron 1 (synOf wZ (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F)) y) -
        smulKron 1 (synOf wZ (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F)) y) * M)) =
    (Fintype.card (Fin n → F) : ℝ)⁻¹ * ∑ v : Fin n → F,
      Ψ.stateSqNorm (M * smulKron 1 (wZ v) - smulKron 1 (wZ v) * M) := by
  have h := linear_measurement_commutator_parseval wZ LinearMap.id Ψ M
  have htop : CL.perp (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F)).ker = ⊤ := by
    ext x
    simp [CL.mem_perp]
  rw [htop] at h
  have hc : Fintype.card (⊤ : Submodule F (Fin n → F)) = Fintype.card (Fin n → F) :=
    Fintype.card_congr (Submodule.topEquiv : (⊤ : Submodule F (Fin n → F)) ≃ₗ[F] _).toEquiv
  rw [hc] at h
  refine h.trans (congrArg (fun r : ℝ => (Fintype.card (Fin n → F) : ℝ)⁻¹ * r) ?_)
  exact Fintype.sum_equiv (Submodule.topEquiv : (⊤ : Submodule F (Fin n → F)) ≃ₗ[F] _).toEquiv
    _ _ (fun _ => rfl)

omit [StarModule ℂ 𝒜] [StarModule ℂ ℬ] in
/-- The `L`-perpendicular readout transfers to the uniform Pauli error on `ker L`. -/
theorem kernel_commutator_parseval (L : (Fin n → F) →ₗ[F] (Fin n → F))
    (Ψ : BipartiteModel 𝒞 (Matrix (Fin n → F) (Fin n → F) 𝒜) ℬ)
    (M : Matrix (Fin n → F) (Fin n → F) 𝒜) :
    (∑ y : Fin n → F, Ψ.stateSqNorm
      (M * smulKron 1 (synOf wX (CL.lperp L) y) - smulKron 1 (synOf wX (CL.lperp L) y) * M)) =
    (Fintype.card L.ker : ℝ)⁻¹ * ∑ v : L.ker,
      Ψ.stateSqNorm (M * smulKron 1 (wX v.1) - smulKron 1 (wX v.1) * M) := by
  have h := linear_measurement_commutator_parseval wX (CL.lperp L) Ψ M
  let e : CL.perp (CL.lperp L).ker ≃ L.ker :=
    { toFun v := ⟨v.1, by simpa only [CL.ker_lperp, CL.perp_perp] using v.2⟩
      invFun v := ⟨v.1, by simpa only [CL.ker_lperp, CL.perp_perp] using v.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine h.trans ?_
  rw [Fintype.card_congr e]
  congr 1
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- The twirl error controlled directly by the two projective-readout commutator errors. -/
theorem pauli_twirl_readout_dist_le [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
    (L : (Fin n → F) →ₗ[F] (Fin n → F)) (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
    (M : POVMIn A (Matrix (Fin n → F) (Fin n → F) 𝒜)) :
    (∑ a, (Ξ.reg (Fin n → F)).stateSqNorm (averageX L.ker (dephaseZ (M.op a)) - M.op a)) ≤
      4 * (∑ a, ∑ y : Fin n → F, (Ξ.reg (Fin n → F)).stateSqNorm
        (M.op a * smulKron 1 (synOf wZ (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F)) y) -
          smulKron 1 (synOf wZ (LinearMap.id : (Fin n → F) →ₗ[F] (Fin n → F)) y) * M.op a)) +
      4 * (∑ a, ∑ y : Fin n → F, (Ξ.reg (Fin n → F)).stateSqNorm
        (M.op a * smulKron 1 (synOf wX (CL.lperp L) y) -
          smulKron 1 (synOf wX (CL.lperp L) y) * M.op a)) := by
  simp_rw [fine_commutator_parseval, kernel_commutator_parseval, ← Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a v : _ => (Ξ.reg (Fin n → F)).stateSqNorm
      (M.op a * smulKron 1 (wZ v) - smulKron 1 (wZ v) * M.op a)),
    Finset.sum_comm (f := fun a (v : L.ker) => (Ξ.reg (Fin n → F)).stateSqNorm
      (M.op a * smulKron 1 (wX v.1) - smulKron 1 (wX v.1) * M.op a))]
  exact pauli_twirl_dist_le L Ξ M

end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.HidingTests -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Hiding-test chains after coarse-graining consistency

Coarse-graining is performed on the tests' accepted-answer relations. Only then
are the two cross-party estimates combined into a same-side estimate. This is
the order required to avoid the exponentially large fibre loss discussed in
the paper's corrected proof of `lem:intro-sound-2`.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Classical

set_option linter.unusedSectionVars false

/-- Telescoping the consecutive differences of a finite operator chain. -/
theorem operator_chain_telescope {R : Type*} [AddCommGroup R] (P : ℕ → R) (n : ℕ) :
    (∑ i ∈ Finset.range n, (P i - P (i + 1))) = P 0 - P n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; abel

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
variable {X Y A B C J : Type*}
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype A] [Fintype B] [Fintype C] [DecidableEq C] [Fintype J] [DecidableEq J]

/-- Two measurements consistent with the same opposite-party measurement are close
on their own side. There is no outcome-cardinality factor. -/
theorem same_side_via_common_other (P Q : C → 𝒜) (R : C → ℬ) :
    (∑ z, Ψ.stateSqNorm (P z - Q z)) ≤
      2 * (∑ z, Ψ.xSqNorm (P z) (R z)) + 2 * ∑ z, Ψ.xSqNorm (Q z) (R z) := by
  have h := Ψ.sum_snorm_sq_triangle univ (fun z => Ψ.πA (P z)) (fun z => Ψ.πB (R z))
    (fun z => Ψ.πA (Q z))
  simp_rw [Ψ.snorm_sub_comm (Ψ.πB (R _)) (Ψ.πA (Q _))] at h
  simpa only [BipartiteModel.xSqNorm, BipartiteModel.xNorm, BipartiteModel.stateSqNorm,
    BipartiteModel.stateNorm, map_sub] using h

/-- The hiding-same test and the common-type consistency test give the required
same-side marginal relation, with explicit loss `4ε/c₁ + 4ε/c₂`. -/
theorem hiding_same_side_estimate [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder ℬ]
    [StarOrderedRing ℬ] (G : Game X Y A B) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : X → POVMIn A 𝒜) (MB : Y → POVMIn B ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue G MA MB ≤ ε)
    (D : J → ℝ) (hD : ∀ j, 0 ≤ D j) (q₁ q₂ : J → X × Y)
    (hBob : ∀ j, (q₁ j).2 = (q₂ j).2)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hpush₁ : ∀ p : X × Y, c₁ * ∑ j ∈ univ.filter (fun j => q₁ j = p), D j ≤ G.μ p.1 p.2)
    (hpush₂ : ∀ p : X × Y, c₂ * ∑ j ∈ univ.filter (fun j => q₂ j = p), D j ≤ G.μ p.1 p.2)
    (f₁ f₂ : J → A → C) (g : J → B → C)
    (hcheck₁ : ∀ j a b, G.D (q₁ j).1 (q₁ j).2 a b = true → f₁ j a = g j b)
    (hcheck₂ : ∀ j a b, G.D (q₂ j).1 (q₂ j).2 a b = true → f₂ j a = g j b) :
    (∑ j, D j * ∑ z, Ψ.stateSqNorm
      (((MA (q₁ j).1).map (f₁ j)).op z - ((MA (q₂ j).1).map (f₂ j)).op z)) ≤
        4 * (ε / c₁) + 4 * (ε / c₂) := by
  have h₁ := agreement_subtest_average Ψ G hΨ MA MB hfail D hD q₁ hc₁ hpush₁ f₁ g hcheck₁
  have h₂ := agreement_subtest_average Ψ G hΨ MA MB hfail D hD q₂ hc₂ hpush₂ f₂ g hcheck₂
  have hpoint j := same_side_via_common_other Ψ
    (fun z => ((MA (q₁ j).1).map (f₁ j)).op z)
    (fun z => ((MA (q₂ j).1).map (f₂ j)).op z)
    (fun z => ((MB (q₁ j).2).map (g j)).op z)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ univ) =>
    mul_le_mul_of_nonneg_left (hpoint j) (hD j)
  simp only [mul_add, Finset.sum_add_distrib,
    mul_left_comm (b := (2 : ℝ)), ← Finset.mul_sum] at hsum
  have hcommon : (∑ j, D j * ∑ z, Ψ.xSqNorm
      (((MA (q₂ j).1).map (f₂ j)).op z) (((MB (q₁ j).2).map (g j)).op z)) =
      ∑ j, D j * ∑ z, Ψ.xSqNorm
        (((MA (q₂ j).1).map (f₂ j)).op z) (((MB (q₂ j).2).map (g j)).op z) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [hBob j]
  rw [hcommon] at hsum
  linarith

/-- A chain of `n` hiding levels costs `n` times the sum of its squared edge errors. -/
theorem stateSqNorm_hiding_chain (P : ℕ → 𝒜) (n : ℕ) :
    Ψ.stateSqNorm (P 0 - P n) ≤
      (n : ℝ) * ∑ i ∈ Finset.range n, Ψ.stateSqNorm (P i - P (i + 1)) := by
  have h := Ψ.stateSqNorm_sum_le (fun i : Fin n => P i.val - P (i.val + 1))
  rw [Fin.sum_univ_eq_sum_range (fun i => P i - P (i + 1)) n,
    Fin.sum_univ_eq_sum_range (fun i => Ψ.stateSqNorm (P i - P (i + 1))) n,
    operator_chain_telescope, Fintype.card_fin] at h
  exact h

/-- The averaged hiding chain, with one error bound per edge and no dependence on the
number of outcomes or sampled question seeds. -/
theorem hiding_chain_average (D : J → ℝ) (hD : ∀ j, 0 ≤ D j)
    (P : ℕ → J → C → 𝒜) (n : ℕ) (δ : ℕ → ℝ)
    (hstep : ∀ i < n, (∑ j, D j * ∑ z, Ψ.stateSqNorm (P i j z - P (i + 1) j z)) ≤ δ i) :
    (∑ j, D j * ∑ z, Ψ.stateSqNorm (P 0 j z - P n j z)) ≤
      (n : ℝ) * ∑ i ∈ Finset.range n, δ i := by
  calc
    _ ≤ ∑ j, D j * ∑ z, (n : ℝ) * ∑ i ∈ Finset.range n,
        Ψ.stateSqNorm (P i j z - P (i + 1) j z) := by
      apply Finset.sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hD j)
      exact Finset.sum_le_sum fun z _ => stateSqNorm_hiding_chain Ψ (fun i => P i j z) n
    _ = (n : ℝ) * ∑ i ∈ Finset.range n,
        ∑ j, D j * ∑ z, Ψ.stateSqNorm (P i j z - P (i + 1) j z) := by
      simp_rw [← Finset.mul_sum, mul_left_comm (b := (n : ℝ))]
      rw [← Finset.mul_sum]
      congr 1
      simp_rw [Finset.sum_comm (s := (univ : Finset C)) (t := Finset.range n), Finset.mul_sum]
      rw [Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun i hi => hstep i (Finset.mem_range.mp hi)) (Nat.cast_nonneg n)

/-- With a uniform edge bound, the total hiding-chain error is at most `n² δ`. -/
theorem hiding_chain_uniform (D : J → ℝ) (hD : ∀ j, 0 ≤ D j)
    (P : ℕ → J → C → 𝒜) (n : ℕ) {δ : ℝ}
    (hstep : ∀ i < n, (∑ j, D j * ∑ z, Ψ.stateSqNorm (P i j z - P (i + 1) j z)) ≤ δ) :
    (∑ j, D j * ∑ z, Ψ.stateSqNorm (P 0 j z - P n j z)) ≤ (n : ℝ) ^ 2 * δ := by
  have h := hiding_chain_average Ψ D hD P n (fun _ => δ) hstep
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_two, mul_assoc] using h

end MIPRE.Introspection

end

end


