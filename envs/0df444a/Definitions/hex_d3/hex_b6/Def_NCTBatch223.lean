-- Prove2me | Definitions.hex_d3.hex_b6.Def_NCTBatch223
-- name    : NCTBatch223
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:50:43.781714+00:00
-- url     : https://prove2.me/theorems/d3b6484b-25c5-564f-a81e-a3b860f26917
-- title:
--   Parameters and decision routine of the reduced verifier
-- statement:
--   The parameter routine computes the size and field data for the polynomial proof system. These data determine the decision predicate used to check the reduced answers.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/AnswerReduction/ArDecider.lean
--   Companion modules in the same revision include MIPRE.Background.AnswerReduction.Params, MIPRE.Background.AnswerReduction.DecideProg, MIPRE.Background.AnswerReduction.ArSampler.

import Definitions.hex_5e.hex_4b.Def_NCTBatch216
import Definitions.hex_d9.hex_2a.Def_NCTBatch129
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_75.hex_95.Def_NCTBatch124
import Definitions.hex_72.hex_80.Def_NCTBatch163
import Definitions.hex_83.hex_49.Def_NCTBatch180
import Definitions.hex_5e.hex_bd.Def_NCTBatch159

/- MIPRE.Background.AnswerReduction.Params -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The PCP parameters of answer reduction, and the routine computing them

Pieces AR-3d and AR-3f of `planning/answer-reduction.md`. At index `n`, with the parameters
`(λ, μ, σ)`, answer reduction runs the PCP of a `PcpDecider` at `pcpparams(n, T, Q, σ)` with
`Q = (λn + 1)^μ` the input sampler's budget and `T = 2^{(Q + 5)(μ + 1)}` (`tPcp`): an input
decider within its budget `2^Q (|d| + 1)^μ` accepts honest answers, of length at most `2^Q`,
within `T` steps, which is what the PCP's completeness asks. `m` and `m'` are powers of two, so
this is a `PcpFamily` (`family`).

The routine `parProg` computes the family's parameters `pd n` from `n`, with `(λ, μ, σ)`
hardcoded. Its budgets' routine `budCore` computes `(Q, T)`: `λ` and `n` in unary (`λ` replaced
by `0` at the index `0`, where it is not needed, so that no step is longer than `Q`), `Q` by a
power loop, `μ` in unary and `T` from both. Then the PCP's parameter program gives `(k, m, s)`,
and `k, m, s` are written in unary. `parProg_runs` is its correctness.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Cost Cost.PolyTimeFun CL.Detyping.Program Pipeline SAT StageProg

variable (PD : PcpDecider) (lam mu sigma : ℕ)

/-- The input sampler's budget `Q = (λn + 1)^μ`. -/
abbrev arQ (n : ℕ) : ℕ := (lam * n + 1) ^ mu

/-- The PCP's time bound `T = 2^{(Q + 5)(μ + 1)}`: an input decider running within
`2^Q (|d| + 1)^μ` on inputs of answers at most `2^Q` long accepts within `T`. -/
abbrev tPcp (n : ℕ) : ℕ := 2 ^ ((arQ lam mu n + 5) * (mu + 1))

/-- **The PCP parameters at index `n`**: `pcpparams(n, T, Q, σ)`. -/
def arPar (n : ℕ) : PcpParams := PD.params n (tPcp lam mu n) (arQ lam mu n) sigma

theorem arPar_hk (n : ℕ) : 1 ≤ (arPar PD lam mu sigma n).k :=
  (PD.odd_k _ _ _ _).pos

theorem pow_size_sub_one {m : ℕ} (h : ∃ j, m = 2 ^ j) : m = 2 ^ (m.size - 1) := by
  obtain ⟨j, rfl⟩ := h
  rw [Nat.size_pow, Nat.add_sub_cancel]

theorem size_sub_one_le {m k : ℕ} (h : ∃ j, m = 2 ^ j) (hd : m ∣ 2 ^ k) : m.size - 1 ≤ k := by
  rw [pow_size_sub_one h] at hd
  exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp hd

/-- **The family of PCP parameters** of answer reduction. -/
def family : PcpFamily where
  par := arPar PD lam mu sigma
  hk := arPar_hk PD lam mu sigma
  jm n := (arPar PD lam mu sigma n).m.size - 1
  jm' n := (arPar PD lam mu sigma n).m'.size - 1
  m_eq n := pow_size_sub_one (PD.m_isPow _ _ _ _)
  m'_eq n := pow_size_sub_one (PD.m'_isPow _ _ _ _)
  jm_le n := size_sub_one_le (PD.m_isPow _ _ _ _) (PD.m_dvd_q _ _ _ _)
  jm'_le n := size_sub_one_le (PD.m'_isPow _ _ _ _) (PD.m'_dvd_q _ _ _ _)

/-! ## The routine -/

namespace ParRoutine

/-- The hardcoded `(λ, μ, σ)`. -/
def hD : PolyTimeFun Data Data := treeHead

/-- Stage 1: `λ` in unary, or `0` at the index `0`, where `λ` is not needed and may be
arbitrarily large. The input is `X₀ = (λ, μ, σ), n`. -/
def pre1 : PolyTimeFun Data Data :=
  ap₂ treePair (ite (ap₂ treeEq treeTail (const Data.nil)) (const (encode (0 : ℕ)))
    (treeHead.comp hD)) (PolyTimeFun.id Data)
def post1 : PolyTimeFun (Data × Data) Data := ap₂ treePair snd fst

/-- Stage 2: `n` in unary; then the base `λn + 1` and the exponent `μ`. -/
def pre2 : PolyTimeFun Data Data := ap₂ treePair (treeTail.comp treeTail) (PolyTimeFun.id Data)
def post2 : PolyTimeFun (Data × Data) Data :=
  ap₂ treePair (ap₂ treePair (encoded.comp ((const ()).cons
      (LowDegree.DegreeArithmetic.mulUnaryProg.comp ((readUnary.comp (treeHead.comp fst)).pair
        (readUnary.comp snd)))))
      (treeHead.comp (treeTail.comp (treeHead.comp (treeTail.comp fst)))))
    (treeTail.comp fst)

/-- Stage 3: `Q = (λn + 1)^μ` in unary, kept in front of the input. -/
def pre3 : PolyTimeFun Data Data := PolyTimeFun.id Data

/-- Stage 4: `μ` in unary; then `(Q, T)` in binary, `T = 2^{(Q + 5)(μ + 1)}`. -/
def preMu : PolyTimeFun Data Data :=
  ap₂ treePair (treeHead.comp (treeTail.comp (treeHead.comp (treeTail.comp (PolyTimeFun.id Data)))))
    (PolyTimeFun.id Data)
def postBud : PolyTimeFun (Data × Data) Data :=
  let Q := readUnary.comp (treeHead.comp fst)
  let E := LowDegree.DegreeArithmetic.mulUnaryProg.comp
    ((ap₂ append Q (const (unary 5))).pair ((const ()).cons (readUnary.comp snd)))
  encoded.comp ((addUnary.comp ((const 0).pair Q)).pair
    (bitsValue.comp (ap₂ append ((map (const false)).comp E) (const [true]))))

/-- Stages 4, 5, 6: `k`, `m`, `s` in unary. -/
def pre4 : PolyTimeFun Data Data := ap₂ treePair treeHead (PolyTimeFun.id Data)
def pre5 : PolyTimeFun Data Data :=
  ap₂ treePair (treeHead.comp (treeTail.comp treeTail)) (PolyTimeFun.id Data)
def pre6 : PolyTimeFun Data Data :=
  ap₂ treePair (treeTail.comp (treeTail.comp (treeTail.comp treeTail))) (PolyTimeFun.id Data)
def postKeep : PolyTimeFun (Data × Data) Data := ap₂ treePair snd fst

/-- **The budgets' routine**, on `((λ, μ, σ), n)`: `(Q, T)` in binary. -/
def budCore : Prog :=
  seqProg (stageProg pre1 toUnaryProg post1) <|
  seqProg (stageProg pre2 toUnaryProg post2) <|
  seqProg (stageProg pre3 powProg postKeep) (stageProg preMu toUnaryProg postBud)

theorem budCore_closed : budCore.WellScoped 1 :=
  seqProg_closed (stageProg_closed _ toUnaryProg_closed _) <|
  seqProg_closed (stageProg_closed _ toUnaryProg_closed _) <|
  seqProg_closed (stageProg_closed _ powProg_closed _) (stageProg_closed _ toUnaryProg_closed _)

/-- The PCP's parameters `(k, m, s)`, from `((Q, T), (λ, μ, σ), n)`. -/
def paramsP : PolyTimeFun Data Data :=
  let n := readNat.comp (treeTail.comp treeTail)
  let Q := readNat.comp (treeHead.comp treeHead)
  let T := readNat.comp (treeTail.comp treeHead)
  let σ := readNat.comp (treeTail.comp (treeTail.comp (treeHead.comp treeTail)))
  encoded.comp (PD.paramsProg.comp (n.pair (T.pair (Q.pair σ))))

/-- `log₂` of a power of two, from its binary encoding, in unary. -/
def logU : PolyTimeFun ℕ Unary := tail.comp ((map (const ())).comp (readBits.comp encoded))

theorem logU_apply (m : ℕ) : logU m = unary (m.size - 1) := by
  change (List.map (fun _ => ()) (readBits (encode m.bits))).tail = _
  rw [readBits_encode, List.map_const', List.tail_replicate, Nat.size_eq_bits_len]
  rfl

/-- `c` copies of a unary numeral. -/
def timesU : ℕ → PolyTimeFun Unary Unary
  | 0 => const []
  | c + 1 => ap₂ append (timesU c) (PolyTimeFun.id Unary)

theorem timesU_apply (c : ℕ) (u : Unary) : timesU c u = unary (c * u.length) := by
  induction c with
  | zero => simp [timesU, unary]
  | succ c ih =>
    simp only [timesU, ap₂_apply, append_apply, ih, id_apply]
    conv_lhs => rw [← unary_length u, ← unary_add]
    rw [length_unary]
    congr 1
    ring

/-- Stage 6's post-processing: the parameters `pd n`. The context is `(m, k, (k, m, s))` in unary
and binary, the answer `s` in unary. -/
def post6 : PolyTimeFun (Data × Data) Data :=
  let us := readUnary.comp snd
  let um := readUnary.comp (treeHead.comp fst)
  let uk := readUnary.comp (treeHead.comp (treeTail.comp fst))
  let m := readNat.comp (treeHead.comp (treeTail.comp (treeTail.comp (treeTail.comp fst))))
  let um' := ap₂ append (ap₂ append ((timesU 5).comp um) (const (unary 5))) us
  let jm := logU.comp m
  let jm' := logU.comp (addUnary.comp ((const 0).pair um'))
  let d (c : ℕ) : PolyTimeFun (Data × Data) Desc :=
    if c < 5 then ((timesU c).comp um).pair (um.pair (jm.pair (const (unary c))))
    else (const []).pair (um'.pair (jm'.pair (const (unary c))))
  encoded.comp (uk.pair (um'.pair (listOf ((List.range 6).map d))))

/-- **The routine's core**, on `((λ, μ, σ), n)`: the budgets, the PCP's parameters, then `k`,
`m`, `s` in unary. -/
def core : Prog :=
  seqProg (stageProg (ap₂ treePair (PolyTimeFun.id Data) (PolyTimeFun.id Data)) budCore postKeep) <|
  seqProg (paramsP PD).code <|
  seqProg (stageProg pre4 toUnaryProg postKeep) <|
  seqProg (stageProg pre5 toUnaryProg postKeep) (stageProg pre6 toUnaryProg post6)

theorem core_closed : (core PD).WellScoped 1 :=
  seqProg_closed (stageProg_closed _ budCore_closed _) <|
  seqProg_closed (PolyTimeFun.closed _) <|
  seqProg_closed (stageProg_closed _ toUnaryProg_closed _) <|
  seqProg_closed (stageProg_closed _ toUnaryProg_closed _) (stageProg_closed _ toUnaryProg_closed _)

theorem seq_runs {p q : Prog} (hq : q.WellScoped 1) {x y r : Data}
    (hp : ∃ t, p.Runs x y t) (hq' : ∃ t, q.Runs y r t) : ∃ t, (seqProg p q).Runs x r t := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq'
  exact ⟨_, seqProg_runs hq hs ht⟩

theorem bitsVal_pow (Q : ℕ) : bitsVal (List.replicate Q false ++ [true]) = 2 ^ Q := by
  induction Q with
  | zero => rfl
  | succ Q ih =>
    rw [List.replicate_succ, List.cons_append, bitsVal_cons, ih, Nat.bit_val, pow_succ]
    simp [Bool.toNat]
    ring

theorem map_const_toFun {α β : Type*} [SizedEncoding α] [SizedEncoding β] (b : β)
    (l : List α) : l.map (const b : PolyTimeFun α β).toFun = List.replicate l.length b := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.map_cons, ih, List.length_cons, List.replicate_succ]; rfl

theorem unary_mul_succ (a b : ℕ) :
    () :: unary (a * b) = unary (a * b + 1) := by
  simp [unary, List.replicate_succ]

end ParRoutine

open ParRoutine in
/-- **The parameter routine** of answer reduction, with `(λ, μ, σ)` hardcoded. -/
def parProg : Prog := hardcode (core PD) (encode (lam, mu, sigma))

theorem parProg_closed : (parProg PD lam mu sigma).WellScoped 1 :=
  hardcode_wellScoped (ParRoutine.core_closed PD) _

open ParRoutine in
theorem post6_apply (n : ℕ) :
    post6 (Data.cons (encode (unary (arPar PD lam mu sigma n).m))
        (Data.cons (encode (unary (arPar PD lam mu sigma n).k))
          (encode ((arPar PD lam mu sigma n).k, (arPar PD lam mu sigma n).m,
            (arPar PD lam mu sigma n).s))),
      encode (unary (arPar PD lam mu sigma n).s)) = (family PD lam mu sigma).pd n := by
  set P := arPar PD lam mu sigma n with hP
  have hm' : unary (5 * P.m) ++ unary 5 ++ unary P.s = unary P.m' := by
    rw [← unary_add, ← unary_add]; rfl
  simp only [post6, comp_apply, pair_apply, fst_apply, snd_apply, treeHead_cons, treeTail_cons,
    encode_prod, readUnary_encode, readNat_encode, ap₂_apply, append_apply, const_apply,
    timesU_apply, length_unary, hm', logU_apply, addUnary_apply, listOf_apply, encoded_apply]
  simp only [PcpFamily.pd, family, PcpFamily.desc]
  congr 3
  simp [List.range_succ, List.ofFn_succ, hP, timesU_apply, logU_apply, readNat_encode, unary,
    PcpFamily.desc]
  have hs : (arPar PD lam mu sigma n).m' = 5 * (arPar PD lam mu sigma n).m +
      ((arPar PD lam mu sigma n).s + 1 + 1 + 1 + 1 + 1) := by simp only [PcpParams.m']; ring
  refine ⟨?_, by rw [hs]⟩
  rw [hs, List.replicate_add]
  simp [List.replicate_succ]

open ParRoutine in
/-- **The budgets' routine computes `(Q, T)`.** -/
theorem budCore_runs (n : ℕ) :
    ∃ t, budCore.Runs (.cons (encode (lam, mu, sigma)) (encode n))
      (encode (arQ lam mu n, tPcp lam mu n)) t := by
  let X0 : Data := .cons (encode (lam, mu, sigma)) (encode n)
  let lam' : ℕ := if n = 0 then 0 else lam
  have hl : lam' * n = lam * n := by by_cases hn : n = 0 <;> simp [lam', hn]
  obtain ⟨t1, h1⟩ := toUnaryProg_runs lam'
  obtain ⟨s1, S1⟩ := stageProg_runs pre1 toUnaryProg_closed post1 X0 (encode lam') X0 _ t1
    (by
      by_cases hn : n = 0
      · subst hn
        have h0 : (encode (0 : ℕ) : Data) = .nil := rfl
        simp [pre1, X0, lam', encode_prod, treeEq_apply, h0]
      · have : (encode n : Data) ≠ .nil := by
          intro h
          exact hn (encode_injective (h.trans rfl : (encode n : Data) = encode (0 : ℕ)))
        simp [pre1, hD, X0, lam', hn, encode_prod, treeEq_apply, this]) h1
  let X1 : Data := .cons (encode (unary lam')) X0
  obtain ⟨t2, h2⟩ := toUnaryProg_runs n
  obtain ⟨s2, S2⟩ := stageProg_runs pre2 toUnaryProg_closed post2 X1 (encode n) X1 _ t2 rfl h2
  have hpost2 : post2 (X1, encode (unary n)) =
      .cons (encode (unary (lam * n + 1), mu)) X0 := by
    simp only [post2, ap₂_apply, treePair_apply, comp_apply, fst_apply, snd_apply,
      treeHead_cons, treeTail_cons, readUnary_encode, cons_apply, const_apply, pair_apply,
      LowDegree.DegreeArithmetic.mulUnaryProg_apply, length_unary, encoded_apply,
      unary_mul_succ, X1, X0, encode_prod, hl]
  rw [hpost2] at S2
  obtain ⟨t3, h3⟩ := powProg_runs (unary (lam * n + 1)) mu
  obtain ⟨s3, S3⟩ := stageProg_runs pre3 powProg_closed postKeep _ _ X0 _ t3 rfl h3
  simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply, length_unary] at S3
  let X3 : Data := .cons (encode (unary (arQ lam mu n))) X0
  obtain ⟨t4, h4⟩ := toUnaryProg_runs mu
  obtain ⟨s4, S4⟩ := stageProg_runs preMu toUnaryProg_closed postBud X3 (encode mu) X3 _ t4
    (by simp [preMu, X3, X0, encode_prod]) h4
  have hpost4 : postBud (X3, encode (unary mu)) = encode (arQ lam mu n, tPcp lam mu n) := by
    simp only [postBud, comp_apply, pair_apply, fst_apply, snd_apply, treeHead_cons,
      readUnary_encode, map_apply, ap₂_apply, append_apply, const_apply, addUnary_apply,
      length_unary, encoded_apply, X3, cons_apply, LowDegree.DegreeArithmetic.mulUnaryProg_apply,
      List.length_append, List.length_cons]
    rw [map_const_toFun, length_unary, PolyTimeFun.bitsValue_apply, bitsVal_pow, zero_add]
  rw [hpost4] at S4
  exact seq_runs (seqProg_closed (stageProg_closed _ toUnaryProg_closed _) <|
      seqProg_closed (stageProg_closed _ powProg_closed _) (stageProg_closed _ toUnaryProg_closed _))
    ⟨_, S1⟩ <|
    seq_runs (seqProg_closed (stageProg_closed _ powProg_closed _)
      (stageProg_closed _ toUnaryProg_closed _)) ⟨_, S2⟩ <|
    seq_runs (stageProg_closed _ toUnaryProg_closed _) ⟨_, S3⟩ ⟨_, S4⟩

open ParRoutine in
/-- **The routine's core computes the parameters** of the family, from `((λ, μ, σ), n)`. -/
theorem parCore_runs (n : ℕ) :
    ∃ t, (core PD).Runs (.cons (encode (lam, mu, sigma)) (encode n))
      ((family PD lam mu sigma).pd n) t := by
  set P := arPar PD lam mu sigma n with hP
  let X0 : Data := .cons (encode (lam, mu, sigma)) (encode n)
  obtain ⟨tb, hb⟩ := budCore_runs lam mu sigma n
  obtain ⟨s1, S1⟩ := stageProg_runs (ap₂ treePair (PolyTimeFun.id Data) (PolyTimeFun.id Data))
    budCore_closed postKeep X0 X0 X0 _ tb (by simp) hb
  simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S1
  let X1 : Data := .cons (encode (arQ lam mu n, tPcp lam mu n)) X0
  obtain ⟨t2, -, S2⟩ := (paramsP PD).computes X1
  have hp : paramsP PD X1 = encode (P.k, P.m, P.s) := by
    simp only [paramsP, comp_apply, pair_apply, treeHead_cons, treeTail_cons, readNat_encode,
      encoded_apply, X1, X0, encode_prod, PD.paramsProg_eq]
    rfl
  rw [encode_data, hp] at S2
  let X3 : Data := encode (P.k, P.m, P.s)
  obtain ⟨t4, h4⟩ := toUnaryProg_runs P.k
  obtain ⟨s4, S4⟩ := stageProg_runs pre4 toUnaryProg_closed postKeep X3 (encode P.k) X3 _ t4
    rfl h4
  let X4 : Data := .cons (encode (unary P.k)) X3
  obtain ⟨t5, h5⟩ := toUnaryProg_runs P.m
  obtain ⟨s5, S5⟩ := stageProg_runs pre5 toUnaryProg_closed postKeep X4 (encode P.m) X4 _ t5
    rfl h5
  let X5 : Data := .cons (encode (unary P.m)) X4
  obtain ⟨t6, h6⟩ := toUnaryProg_runs P.s
  obtain ⟨s6, S6⟩ := stageProg_runs pre6 toUnaryProg_closed post6 X5 (encode P.s) X5 _ t6
    rfl h6
  rw [post6_apply] at S6
  exact seq_runs (seqProg_closed (PolyTimeFun.closed _) <|
      seqProg_closed (stageProg_closed _ toUnaryProg_closed _) <|
      seqProg_closed (stageProg_closed _ toUnaryProg_closed _)
        (stageProg_closed _ toUnaryProg_closed _)) ⟨_, S1⟩ <|
    seq_runs (seqProg_closed (stageProg_closed _ toUnaryProg_closed _) <|
      seqProg_closed (stageProg_closed _ toUnaryProg_closed _)
        (stageProg_closed _ toUnaryProg_closed _)) ⟨_, S2⟩ <|
    seq_runs (seqProg_closed (stageProg_closed _ toUnaryProg_closed _)
        (stageProg_closed _ toUnaryProg_closed _)) ⟨_, S4⟩ <|
    seq_runs (stageProg_closed _ toUnaryProg_closed _) ⟨_, S5⟩ ⟨_, S6⟩

/-- **The routine computes the parameters** of the family. -/
theorem parProg_runs (n : ℕ) :
    ∃ t, (parProg PD lam mu sigma).Runs (encode n) ((family PD lam mu sigma).pd n) t := by
  obtain ⟨t, h⟩ := parCore_runs PD lam mu sigma n
  exact ⟨_, hardcode_time (ParRoutine.core_closed PD) h⟩

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.DecideProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The answer-reduced decision, as a program

Piece AR-3e of `planning/answer-reduction.md`: polynomial-time functions computing the decision on
blocks of `MIPRE/Background/AnswerReduction/DecideSpec`, each with the law that it computes its
specification (`verdictP_apply` for the whole). The type-dependent control is a finite table of
the type pair (`PolyTimeFun.finiteFunction`); the field arithmetic is the introspection stage
programs'.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Cost Cost.PolyTimeFun StageProg Pcp Introspection.FieldLineCheck
  Introspection.FieldQuestionProgram Introspection.SeededLineProgram Introspection.LineProgram
  CL.Detyping.Program

/-! ## Cutting a list into runs -/

def chunkStep :
    PolyTimeFun ((List BitStr × List (List BitStr)) × Unary) (List BitStr × List (List BitStr)) :=
  (drop.comp ((fst.comp fst).pair snd)).pair
    (cons (take.comp ((fst.comp fst).pair snd)) (snd.comp fst))

theorem chunkStep_apply (v : List BitStr) (vs : List (List BitStr)) (w : Unary) :
    chunkStep ((v, vs), w) = (v.drop w.length, v.take w.length :: vs) := rfl

theorem chunkStep_fold (n : ℕ) (w : Unary) (v : List BitStr) (vs : List (List BitStr)) :
    ((List.replicate n w).foldl chunkStep.step (v, vs)).2 =
      (chunks w.length n v).reverse ++ vs := by
  induction n generalizing v vs with
  | zero => simp [chunks]
  | succ n ih =>
    change ((List.replicate n w).foldl chunkStep.step
      (v.drop w.length, v.take w.length :: vs)).2 = _
    rw [ih]
    simp [chunks, List.append_assoc]

/-- **Cutting into runs**, as a program: `(n, w, l) ↦ chunks w n l`. -/
def chunksProg : PolyTimeFun (Unary × Unary × List BitStr) (List (List BitStr)) :=
  let scan := foldlAdd chunkStep 2 (by
    rintro ⟨v, vs⟩ w
    have he := esize_list_append (v.take w.length) (v.drop w.length)
    rw [List.take_append_drop] at he
    simp only [chunkStep_apply, esize_prod, esize_list_cons, Polynomial.eval_ofNat]
    omega)
  congr ((PolyTimeFun.reverse.comp snd).comp (scan.comp
    ((replicate.comp (fst.pair (fst.comp snd))).pair ((snd.comp snd).pair (const [])))))
    (fun p => chunks p.2.1.length p.1.length p.2.2) (by
      rintro ⟨n, w, v⟩
      change (((List.replicate n.length w).foldl chunkStep.step (v, [])).2).reverse = _
      rw [chunkStep_fold, List.append_nil, List.reverse_reverse])

@[simp] theorem chunksProg_apply (n w : Unary) (l : List BitStr) :
    chunksProg (n, w, l) = chunks w.length n.length l := rfl

/-! ## Reading a finite type -/

section Finite

variable {α : Type*} [SizedEncoding α] [Inhabited α]

/-- Reading a value among a list of candidates, by comparing encodings; the default otherwise. -/
def decodeAmong : List α → PolyTimeFun Data α
  | [] => const default
  | a :: as => ite (ap₂ treeEq (PolyTimeFun.id Data) (const (encode a))) (const a) (decodeAmong as)

theorem decodeAmong_encode (l : List α) (a : α) (h : a ∈ l) : decodeAmong l (encode a) = a := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    simp only [decodeAmong, PolyTimeFun.ite_apply, ap₂_apply, treeEq_apply, id_apply, const_apply]
    by_cases hb : a = b
    · subst hb; simp
    · have : (encode a : Data) ≠ encode b := fun he => hb (encode_injective he)
      simp only [this, decide_false, Bool.false_eq_true, if_false]
      exact ih ((List.mem_cons.mp h).resolve_left hb)

variable [Fintype α]

/-- **Reading a value of a finite type** off any datum. -/
def readFinite : PolyTimeFun Data α := decodeAmong Finset.univ.toList

@[simp] theorem readFinite_encode (a : α) : (readFinite : PolyTimeFun Data α) (encode a) = a :=
  decodeAmong_encode _ a (by simp)

end Finite

/-! ## The line-versus-point check -/

/-- The line, the point, the polynomials and the values. -/
abbrev LvpIn := (Unary × List BitStr × List BitStr × List BitStr) × List (List BitStr) × List BitStr

/-- `lvpB`, as a program. -/
def lvpBP : PolyTimeFun LvpIn Bool :=
  let item : PolyTimeFun ((List BitStr × BitStr) × (Unary × List BitStr × List BitStr ×
      List BitStr)) Bool := lineCheckProg.comp (snd.pair ((fst.comp fst).pair (snd.comp fst)))
  SAT.allBoolProg.comp ((mapWith item).comp ((zip.comp snd).pair fst))

@[simp] theorem lvpBP_apply (kU : Unary) (base dir pt : List BitStr) (polys : List (List BitStr))
    (vals : List BitStr) : lvpBP ((kU, base, dir, pt), polys, vals) = lvpB kU base dir pt polys vals := by
  simp only [lvpBP, comp_apply, pair_apply, fst_apply, snd_apply, mapWith_apply, zip_apply,
    SAT.allBoolProg_apply, lvpB, List.all_map]
  rfl

/-! ## The low-degree subtest of a copy -/

/-- Width, copy, test type, the two runs of blocks, polynomials and values. -/
abbrev LdIn := Unary × Desc × ℕ × Blocks × Blocks × List (List BitStr) × List BitStr

section Ld

def kL : PolyTimeFun LdIn Unary := fst
def dL : PolyTimeFun LdIn Desc := fst.comp snd
def τL : PolyTimeFun LdIn ℕ := fst.comp (snd.comp snd)
def xL : PolyTimeFun LdIn Blocks := fst.comp (snd.comp (snd.comp snd))
def yL : PolyTimeFun LdIn Blocks := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def polysL : PolyTimeFun LdIn (List (List BitStr)) :=
  fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
def valsL : PolyTimeFun LdIn (List BitStr) :=
  snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))

def oL : PolyTimeFun LdIn Unary := fst.comp dL
def szL : PolyTimeFun LdIn Unary := fst.comp (snd.comp dL)
def jwL : PolyTimeFun LdIn Unary := fst.comp (snd.comp (snd.comp dL))
def cL : PolyTimeFun LdIn Unary := snd.comp (snd.comp (snd.comp dL))

def sliceLd (l : PolyTimeFun LdIn (List BitStr)) : PolyTimeFun LdIn (List BitStr) :=
  sliceP.comp (oL.pair (szL.pair l))

def seedLd : PolyTimeFun LdIn BitStr :=
  (headD []).comp (drop.comp ((snd.comp (snd.comp yL)).pair cL))

def isτL (t : ℕ) : PolyTimeFun LdIn Bool := ap₂ SAT.ArrayProg.eqNat τL (const t)

def dirLd : PolyTimeFun LdIn (List BitStr) :=
  ite (isτL 1) (axisDirectionProg.comp ((kL.pair (jwL.pair szL)).pair seedLd))
    (selectedDirectionProg.comp ((kL.pair (jwL.pair seedLd)).pair
      (sliceLd (fst.comp (snd.comp yL)))))

def baseLd : PolyTimeFun LdIn (List BitStr) :=
  ite (isτL 1) (axisRepresentativeProg.comp ((kL.pair (jwL.pair seedLd)).pair
      (sliceLd (fst.comp yL))))
    (ite (isτL 2) (lineRepresentativeProg.comp (kL.pair ((sliceLd (fst.comp yL)).pair dirLd)))
      (sliceLd (fst.comp yL)))

/-- `ldB`, as a program. -/
def ldBP : PolyTimeFun LdIn Bool :=
  lvpBP.comp ((kL.pair (baseLd.pair (dirLd.pair (sliceLd (fst.comp xL))))).pair
    (polysL.pair valsL))

@[simp] theorem ldBP_apply (kU : Unary) (d : Desc) (τ : ℕ) (X Y : Blocks)
    (polys : List (List BitStr)) (vals : List BitStr) :
    ldBP (kU, d, τ, X, Y, polys, vals) = ldB kU d τ X Y polys vals := by
  simp only [ldBP, comp_apply, pair_apply, lvpBP_apply, ldB, kL, polysL, valsL, fst_apply,
    snd_apply, baseLd, dirLd, PolyTimeFun.ite_apply, isτL, ap₂_apply, SAT.ArrayProg.eqNat_apply,
    const_apply, decide_eq_true_eq, τL, jwL, szL, dL, seedLd, cL, yL, xL, sliceLd, sliceP_apply,
    oL, headD_apply, drop_apply, ptMapL, dirB, selDirL, seedOf]

end Ld

/-! ## The bounded parse -/

theorem decode_listBits_eq_some {d : Data} {bs : List BitStr} :
    (decode d : Option (List BitStr)) = some bs ↔ d = encode bs := by
  constructor
  · change Data.toList? decode d = some bs → d = Data.ofList encode bs
    induction d generalizing bs with
    | nil =>
      intro h
      simp only [Data.toList?, Option.some.injEq] at h
      subst h
      rfl
    | cons h tl _ ihtl =>
      intro hx
      simp only [Data.toList?, Option.bind_eq_bind, Option.bind_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hx
      obtain ⟨b, hb, l, hl, rfl⟩ := hx
      rw [OracleDecider.decode_bitStr_eq_some.mp hb, ihtl hl]
      rfl
  · rintro rfl
    exact SizedEncoding.decode_encode bs

theorem readBits_rawList_encode (bs : List BitStr) :
    (rawList (encode bs)).map readBits = bs := by
  rw [rawList_encode, List.map_map]
  conv_rhs => rw [← List.map_id bs]
  apply List.map_congr_left
  intro b _
  exact readBits_encode b

/-- The blocks a serialized answer lists, whether or not it is well formed. -/
def rawBlocks (s : BitStr) : List BitStr := (rawList (Data.parse s)).map readBits

/-- **The bounded parse**, as a program: `(k, c, s)` to whether `s` parses to `c` blocks of `k`
bits, and the blocks. -/
def parseBP : PolyTimeFun (Unary × Unary × BitStr) (Bool × List BitStr) :=
  let d := OracleDecider.parseF.comp (snd.comp snd)
  let bs := (map readBits).comp (rawListP.comp d)
  (OracleDecider.andB (OracleDecider.eqD d (encoded.comp bs))
    (OracleDecider.andB (OracleDecider.eqD (encoded.comp (length.comp bs)) (encoded.comp (fst.comp snd)))
      (SAT.widthsProg.comp ((unaryToBin.comp fst).pair bs)))).pair bs

theorem parseBP_apply (kU cU : Unary) (s : BitStr) :
    parseBP (kU, cU, s) = ((parseB kU.length cU.length s).isSome, rawBlocks s) ∧
      ∀ bs, parseB kU.length cU.length s = some bs → rawBlocks s = bs := by
  have hraw : (rawListP (Data.parse s)).map readBits = rawBlocks s := rfl
  simp only [parseBP, pair_apply, OracleDecider.andB_apply, OracleDecider.eqD_apply, comp_apply,
    fst_apply, snd_apply, encoded_apply, map_apply, OracleDecider.parseF_apply, length_apply,
    SAT.widthsProg_apply, unaryToBin_apply, hraw]
  unfold parseB
  rcases hd : (decode (Data.parse s) : Option (List BitStr)) with _ | bs
  · have hne : Data.parse s ≠ encode (rawBlocks s) := fun he =>
      absurd (hd ▸ decode_listBits_eq_some.mpr he) (by simp)
    refine ⟨?_, fun _ h => by cases h⟩
    simp [hne]
  · have he := decode_listBits_eq_some.mp hd
    have hb : rawBlocks s = bs := by rw [rawBlocks, he, readBits_rawList_encode]
    rw [hb]
    refine ⟨?_, fun bs' h => ?_⟩
    · have hu : ((encode (unary bs.length) : Data) = encode cU) ↔ bs.length = cU.length := by
        rw [encode_injective.eq_iff]
        constructor
        · intro h; rw [← h, length_unary]
        · intro h; rw [h, unary_length]
      simp only [he, decide_true, Bool.true_and, hu]
      by_cases hc : bs.length = cU.length ∧ ∀ b ∈ bs, b.length = kU.length
      · rw [if_pos hc]
        simpa [hc.1] using hc.2
      · rw [if_neg hc]
        simp only [Option.isSome_none]
        by_cases hl : bs.length = cU.length
        · have : ¬ ∀ b ∈ bs, b.length = kU.length := fun h => hc ⟨hl, h⟩
          push Not at this
          simpa [hl] using this
        · simp [hl]
    · simp only at h
      split_ifs at h
      cases h
      rfl

/-! ## The number of elements -/

/-- `cntB`, in unary, as a program. -/
def cntP : PolyTimeFun ((Unary × Unary) × PcpTy) Unary :=
  let small := (finiteFunction fun t : PcpTy => decide ((t.1 : ℕ) < 5)).comp snd
  let ty (τ : LIDT.CL.Ty) := (finiteFunction fun t : PcpTy => decide (t.2 = τ)).comp snd
  let m := fst.comp fst
  let m' := snd.comp fst
  let mul (a b : PolyTimeFun ((Unary × Unary) × PcpTy) Unary) :=
    LowDegree.DegreeArithmetic.mulUnaryProg.comp (a.pair b)
  let succ (a : PolyTimeFun ((Unary × Unary) × PcpTy) Unary) := ap₂ append a (const (unary 1))
  let dm := succ (mul m (const (unary dPcp)))
  let dm' := succ (mul m' (const (unary dPcp)))
  let m6 := ap₂ append m' (const (unary 6))
  ite small (ite (ty .point) (const (unary 1)) (ite (ty .aline) (const (unary (dPcp + 1))) dm))
    (ite (ty .point) m6 (ite (ty .aline) (mul m6 (const (unary (dPcp + 1)))) (mul m6 dm')))

@[simp] theorem cntP_apply (mU m'U : Unary) (t : PcpTy) :
    cntP ((mU, m'U), t) = unary (cntB mU.length m'U.length t) := by
  obtain ⟨i, τ⟩ := t
  by_cases hi : (i : ℕ) < 5 <;> cases τ <;>
    simp [cntP, cntB, hi, ← unary_add]
  all_goals rw [unary_add, unary_length]

/-! ## One side -/

/-- The parameters, the game check's verdict, the types, the blocks of the questions and of the
answers. -/
abbrev SideIn := (Unary × Unary × List Desc) × Bool × (ArTy × ArTy) × (Blocks × Blocks) ×
  (List BitStr × List BitStr)

section Side

def kS : PolyTimeFun SideIn Unary := fst.comp fst
def m'S : PolyTimeFun SideIn Unary := fst.comp (snd.comp fst)
def descsS : PolyTimeFun SideIn (List Desc) := snd.comp (snd.comp fst)
def chkS : PolyTimeFun SideIn Bool := fst.comp snd
def tysS : PolyTimeFun SideIn (ArTy × ArTy) := fst.comp (snd.comp snd)
def xS : PolyTimeFun SideIn Blocks := fst.comp (fst.comp (snd.comp (snd.comp snd)))
def yS : PolyTimeFun SideIn Blocks := snd.comp (fst.comp (snd.comp (snd.comp snd)))
def aS : PolyTimeFun SideIn (List BitStr) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def bS : PolyTimeFun SideIn (List BitStr) := snd.comp (snd.comp (snd.comp (snd.comp snd)))

def onTys {β : Type*} [SizedEncoding β] (f : ArTy × ArTy → β) : PolyTimeFun SideIn β :=
  (finiteFunction f).comp tysS

def eqPart : PolyTimeFun SideIn Bool :=
  let idx := onTys fun pq => (eqPlan pq.1 pq.2).getD (0, 0)
  ite (onTys fun pq => (eqPlan pq.1 pq.2).isSome)
    (ap₂ SAT.ArrayProg.eqBits ((SAT.ArrayProg.getD []).comp ((fst.comp idx).pair aS))
      ((SAT.ArrayProg.getD []).comp ((snd.comp idx).pair bS)))
    (const true)

def widthP : PolyTimeFun SideIn Unary :=
  ite (onTys fun pq => decide (pq.2.2.2 = .aline)) (const (unary (dPcp + 1)))
    (ap₂ append (LowDegree.DegreeArithmetic.mulUnaryProg.comp (m'S.pair (const (unary dPcp))))
      (const (unary 1)))

def ldPart : PolyTimeFun SideIn Bool :=
  let idx := onTys fun pq => (ldPlan pq.1 pq.2).getD (0, false)
  let polys := ite (snd.comp idx)
    (chunksProg.comp ((ap₂ append m'S (const (unary 6))).pair (widthP.pair bS)))
    (cons bS (const []))
  ite (onTys fun pq => (ldPlan pq.1 pq.2).isSome)
    (ldBP.comp (kS.pair (((SAT.ArrayProg.getD default).comp ((fst.comp idx).pair descsS)).pair
      ((onTys fun pq => tyNat pq.2.2.2).pair (xS.pair (yS.pair (polys.pair aS)))))))
    (const true)

/-- `sideB`, as a program. -/
def sideBP : PolyTimeFun SideIn Bool :=
  OracleDecider.andB (OracleDecider.andB eqPart ldPart)
    (ite (onTys fun pq => chkPlan pq.1) chkS (const true))

@[simp] theorem sideBP_apply (kU m'U : Unary) (descs : List Desc) (chk : Bool) (p q : ArTy)
    (X Y : Blocks) (A B : List BitStr) :
    sideBP ((kU, m'U, descs), chk, (p, q), (X, Y), (A, B)) =
      sideB kU m'U descs chk p q X Y A B := by
  have hw : List.length (if q.2.2 = LIDT.CL.Ty.aline then unary (dPcp + 1)
      else unary (List.length m'U * dPcp) ++ unary 1) = width m'U.length q.2.2 := by
    by_cases hA : q.2.2 = .aline <;> simp [hA, width]
  have hl : (m'U ++ unary 6).length = m'U.length + 6 := by simp
  rcases hE : eqPlan p q with _ | ⟨α, β⟩ <;> rcases hL : ldPlan p q with _ | ⟨c, ch⟩ <;>
    simp only [sideBP, OracleDecider.andB_apply, eqPart, ldPart, widthP, onTys,
      PolyTimeFun.ite_apply, comp_apply, pair_apply, fst_apply, snd_apply, finiteFunction_apply,
      tysS, kS, m'S, descsS, chkS, xS, yS, aS, bS, ap₂_apply, SAT.ArrayProg.eqBits_apply,
      SAT.ArrayProg.getD_apply, const_apply, ldBP_apply, chunksProg_apply, cons_apply,
      append_apply, LowDegree.DegreeArithmetic.mulUnaryProg_apply, sideB, hE, hL,
      Option.isSome_none, Option.isSome_some, Option.getD_some, if_true, if_false,
      Bool.false_eq_true, hl] <;>
    by_cases h : chkPlan p = true <;> simp [h, hw]

end Side

/-! ## The predicate -/

/-- The parameters, the two game checks' verdicts, the types, the blocks of the questions and
the answers. -/
abbrev VerdictIn := (Unary × Unary × List Desc) × (Bool × Bool) × (ArTy × ArTy) ×
  (Blocks × Blocks) × (BitStr × BitStr)

section Verdict

def parV : PolyTimeFun VerdictIn (Unary × Unary × List Desc) := fst
def chksV : PolyTimeFun VerdictIn (Bool × Bool) := fst.comp snd
def tysV : PolyTimeFun VerdictIn (ArTy × ArTy) := fst.comp (snd.comp snd)
def blocksVP : PolyTimeFun VerdictIn (Blocks × Blocks) := fst.comp (snd.comp (snd.comp snd))
def ansV : PolyTimeFun VerdictIn (BitStr × BitStr) := snd.comp (snd.comp (snd.comp snd))

/-- The parse of one answer, at the type the selector names. -/
def parseV (ty : PolyTimeFun VerdictIn ArTy) (s : PolyTimeFun VerdictIn BitStr) :
    PolyTimeFun VerdictIn (Bool × List BitStr) :=
  let m := fst.comp (snd.comp ((SAT.ArrayProg.getD default).comp ((const 0).pair
    (snd.comp (snd.comp parV)))))
  parseBP.comp ((fst.comp parV).pair
    ((cntP.comp ((m.pair (fst.comp (snd.comp parV))).pair (snd.comp ty))).pair s))

/-- **`verdictB`, as a program.** -/
def verdictP : PolyTimeFun VerdictIn Bool :=
  let pa := parseV (fst.comp tysV) (fst.comp ansV)
  let pb := parseV (snd.comp tysV) (snd.comp ansV)
  let sideIn (sw : Bool) : PolyTimeFun VerdictIn SideIn :=
    let chk := if sw then snd.comp chksV else fst.comp chksV
    let tys := if sw then (snd.comp tysV).pair (fst.comp tysV) else tysV
    let bl := if sw then (snd.comp blocksVP).pair (fst.comp blocksVP) else blocksVP
    let an := if sw then (snd.comp pb).pair (snd.comp pa) else (snd.comp pa).pair (snd.comp pb)
    parV.pair (chk.pair (tys.pair (bl.pair an)))
  let sameTy := (finiteFunction fun pq : ArTy × ArTy => decide (pq.1 = pq.2)).comp tysV
  let eqAns := ite sameTy
    (OracleDecider.eqD (encoded.comp (snd.comp pa)) (encoded.comp (snd.comp pb))) (const true)
  OracleDecider.andB (fst.comp pa) (OracleDecider.andB (fst.comp pb)
    (OracleDecider.andB (OracleDecider.andB eqAns (sideBP.comp (sideIn false)))
      (sideBP.comp (sideIn true))))

theorem verdictP_apply (kU m'U : Unary) (descs : List Desc) (chkP chkQ : Bool) (p q : ArTy)
    (X Y : Blocks) (a b : BitStr) :
    verdictP ((kU, m'U, descs), (chkP, chkQ), (p, q), (X, Y), (a, b)) =
      verdictB kU m'U descs chkP chkQ p q X Y a b := by
  have hpa := parseBP_apply kU (unary (cntB (descs.getD 0 default).2.1.length m'U.length p.2)) a
  have hpb := parseBP_apply kU (unary (cntB (descs.getD 0 default).2.1.length m'U.length q.2)) b
  simp only [length_unary] at hpa hpb
  simp only [verdictP, parseV, OracleDecider.andB_apply, comp_apply, pair_apply, fst_apply,
    snd_apply, parV, chksV, tysV, blocksVP, ansV, SAT.ArrayProg.getD_apply, const_apply,
    cntP_apply, if_true, if_false, Bool.false_eq_true, PolyTimeFun.ite_apply,
    finiteFunction_apply, OracleDecider.eqD_apply, encoded_apply, sideBP_apply, hpa.1, hpb.1,
    verdictB]
  rcases hA : parseB kU.length (cntB (descs.getD 0 default).2.1.length m'U.length p.2) a
    with _ | A <;>
    rcases hB : parseB kU.length (cntB (descs.getD 0 default).2.1.length m'U.length q.2) b
    with _ | B <;> simp only [Option.isSome_none, Option.isSome_some, Bool.false_and,
      Bool.true_and]
  rw [hpa.2 A hA, hpb.2 B hB, acceptsB]
  congr 2
  by_cases hpq : p = q <;> simp [hpq, encode_injective.eq_iff]

end Verdict

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.ArSampler -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The typed answer-reduced sampler

Piece AR-3d of `planning/answer-reduction.md`, concluded: the sampler `Ŝ^ar` of the typed
answer-reduced verifier as a `CL.TypedSampler` over the types `Role × PcpTy`, at the level
`max (ℓ + 1) 3`.

It is the product (`CL.TypedSampler.prodDirect`) of the typed oracularized sampler of the input
sampler (`oracleSampler`, piece O3) and the PCP sampler, answered directly (`pcpDirect`) with the
parameters of `family` computed by `parProg`. Its typed CL functions are those of the typed
game (`typedSampler_cl`), and its program depends only on the input sampler's program and on
`(λ, μ, σ)` (`typedSampler_prog`): the structural half of `lem:ar-sampler-independence`.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open CL SAT Pcp

variable {ℓ : ℕ} (S : Sampler (ℓ + 1)) (PD : PcpDecider) (lam mu sigma : ℕ)

/-- The PCP half, directly answered. -/
def pcpDirect : DirectSampler 3 PcpTy :=
  (family PD lam mu sigma).directSampler (parProg PD lam mu sigma) (parProg_closed PD lam mu sigma)
    (parProg_runs PD lam mu sigma)

/-- **The typed answer-reduced sampler.** -/
def typedSampler : TypedSampler (level ℓ) ArTy :=
  TypedSampler.prodDirect (oracleSampler S) (pcpDirect PD lam mu sigma) (level ℓ) (by omega)
    (le_max_left _ _) (le_max_right _ _)

/-- The typed CL functions are those of the typed answer-reduced game. -/
theorem typedSampler_cl (V : Verifier (ℓ + 1)) (n : ℕ) (w : Player) (rt : ArTy) :
    (typedSampler V.sampler PD lam mu sigma).cl n w rt =
      cl V n ((family PD lam mu sigma).par n) ((family PD lam mu sigma).hk n)
        ((family PD lam mu sigma).sel n) ((family PD lam mu sigma).sel' n) rt := rfl

theorem typedSampler_dim (n : ℕ) :
    (typedSampler S PD lam mu sigma).dim n =
      S.dim n + Pcp.pcpDim (arPar PD lam mu sigma n) * (arPar PD lam mu sigma n).k := rfl

/-- **The program depends only on the input sampler's program** and on `(λ, μ, σ)`. -/
theorem typedSampler_prog :
    (typedSampler S PD lam mu sigma).prog =
      ProductSampler.prog answerProg dimProg (OracleSampler.prog S.prog) (ℓ + 1)
        (parProg PD lam mu sigma) := rfl

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.ArDecider -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The typed answer-reduced decider

Piece AR-3e of `planning/answer-reduction.md`, concluded: the decider of the typed answer-reduced
verifier as a total `CL.TypedDecider` over the types `Role × PcpTy`, whose acceptance law is the
typed predicate `typedPred` of `MIPRE/Background/AnswerReduction/TypedGame` with the game check
`gameCheck` (`accepts_iff`).

The decider is `hardcode core (S̄, D̄, λ, μ, σ)`, one fixed program with the input programs and the
parameters as data. On a typed input `(n, u, x, v, y, a, b)` it runs eight stages, each keeping
its input as context:

1. the PCP parameters `pd n`, by the parameter routine of the sampler (`ParRoutine.core`);
2. `Q = (λn + 1)^μ` and `T = 2^{(Q + 5)(μ + 1)}` (`ParRoutine.budCore`);
3. to 6. the input sampler's full marginals `L^𝖠 x_O`, `L^𝖡 x_O`, `L^𝖠 y_O`, `L^𝖡 y_O` of the
   oracle halves of the two questions, through the universal machine;
7. and 8. the PCP verifier of `PD` on each question's game-check view;

and decides by the program `verdictP` of `MIPRE/Background/AnswerReduction/DecideProg` on what
it read. Unlike the oracularized decider it never runs the input decider, whose program only
enters the PCP verifier's input as data, and every stage halts on every input: the parsing
stages are total, the input sampler halts on every input (`Sampler.halts`), and the PCP
verifier runs on the encoding of a genuine input. So no clock is needed (`total`).
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Cost Cost.PolyTimeFun CL CL.Detyping.Program Pipeline SAT Pcp StageProg ParRoutine

/-! ## Stages -/

/-- A stage: run `p` on an argument read off the context, and keep the context. -/
def stg (arg : PolyTimeFun Data Data) (p : Prog) : Prog :=
  stageProg (ap₂ treePair arg (PolyTimeFun.id Data)) p postKeep

theorem stg_closed (arg : PolyTimeFun Data Data) {p : Prog} (hp : p.WellScoped 1) :
    (stg arg p).WellScoped 1 :=
  stageProg_closed _ hp _

theorem stg_runs (arg : PolyTimeFun Data Data) {p : Prog} (hp : p.WellScoped 1) (X r : Data)
    (h : ∃ t, p.Runs (arg X) r t) : ∃ t, (stg arg p).Runs X (.cons r X) t := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', h'⟩ := stageProg_runs (ap₂ treePair arg (PolyTimeFun.id Data)) hp postKeep X
    (arg X) X r t (by simp) ht
  exact ⟨t', by simpa [postKeep, stg] using h'⟩

/-! ## Reading the context -/

/-- The context `k` stages back. -/
def tails : ℕ → PolyTimeFun Data Data
  | 0 => PolyTimeFun.id Data
  | k + 1 => (tails k).comp treeTail

@[simp] theorem tails_zero (d : Data) : tails 0 d = d := rfl

@[simp] theorem tails_cons (k : ℕ) (a d : Data) : tails (k + 1) (.cons a d) = tails k d := by
  simp [tails, treeTail_cons]

/-- The result of the stage `k` stages back. -/
def res (k : ℕ) : PolyTimeFun Data Data := treeHead.comp (tails k)

/-- The input tuple and the hardcoded data, after `j` stages. -/
def hdat (j : ℕ) : PolyTimeFun Data Data := treeHead.comp (tails j)
def inp (j i : ℕ) : PolyTimeFun Data Data := treeHead.comp ((tails i).comp (treeTail.comp (tails j)))
def inpLast (j : ℕ) : PolyTimeFun Data Data := (tails 6).comp (treeTail.comp (tails j))

def spD (j : ℕ) : PolyTimeFun Data Data := treeHead.comp (hdat j)
def dpD (j : ℕ) : PolyTimeFun Data Data := treeHead.comp (treeTail.comp (hdat j))
def lmsD (j : ℕ) : PolyTimeFun Data Data := treeTail.comp (treeTail.comp (hdat j))

/-- The first `|x| - d` bits: the oracle half. -/
def leftBP : PolyTimeFun (BitStr × Unary) BitStr :=
  reverse.comp (drop.comp ((reverse.comp fst).pair snd))

/-- The last `d` bits: the PCP half. -/
def rightBP : PolyTimeFun (BitStr × Unary) BitStr :=
  reverse.comp (take.comp ((reverse.comp fst).pair snd))

theorem leftBP_apply (l : BitStr) (d : Unary) : leftBP (l, d) = l.take (l.length - d.length) := by
  simp only [leftBP, comp_apply, pair_apply, fst_apply, snd_apply, reverse_apply, drop_apply]
  rw [List.drop_reverse]; simp

theorem rightBP_apply (l : BitStr) (d : Unary) : rightBP (l, d) = l.drop (l.length - d.length) := by
  simp only [rightBP, comp_apply, pair_apply, fst_apply, snd_apply, reverse_apply, take_apply]
  rw [List.take_reverse]; simp

/-- The runs of blocks of a PCP half: `(k, m', z) ↦ blocksOf k m' z`. -/
def blocksOfP : PolyTimeFun (Unary × Unary × BitStr) Blocks :=
  let n := ap₂ append (fst.comp snd) (ap₂ append (fst.comp snd) (const (unary 6)))
  let l := Introspection.BinaryBlock.splitBlocksProg.comp (n.pair (fst.pair (snd.comp snd)))
  (take.comp (l.pair (fst.comp snd))).pair ((take.comp ((drop.comp (l.pair (fst.comp snd))).pair
    (fst.comp snd))).pair (drop.comp ((drop.comp (l.pair (fst.comp snd))).pair (fst.comp snd))))

@[simp] theorem blocksOfP_apply (k m' : Unary) (z : BitStr) :
    blocksOfP (k, m', z) = blocksOf k m' z := by
  simp only [blocksOfP, blocksOf, pair_apply, comp_apply, take_apply, drop_apply, ap₂_apply,
    append_apply, const_apply, fst_apply, snd_apply,
    Introspection.BinaryBlock.splitBlocksProg_apply, List.length_append, length_unary]

/-! ## The stages -/

instance : Inhabited LIDT.CL.Ty := ⟨.point⟩

section Stages

variable (PD : PcpDecider) (ℓ : ℕ)

/-- The PCP parameters `pd`, the width `k` and `m'`, after `j` stages (`j ≥ 1`). -/
def pdD (j : ℕ) : PolyTimeFun Data Data := res (j - 1)
def kD (j : ℕ) : PolyTimeFun Data Unary := readU.comp (treeHead.comp (pdD j))
def m'D (j : ℕ) : PolyTimeFun Data Unary := readU.comp (treeHead.comp (treeTail.comp (pdD j)))

/-- The bits of the question in the input's field `i` (`2` or `4`), after `j` stages. -/
def qBits (j i : ℕ) : PolyTimeFun Data BitStr := readBits.comp (inp j i)

/-- Its oracle half. -/
def oBits (j i : ℕ) : PolyTimeFun Data BitStr :=
  leftBP.comp ((qBits j i).pair (dimProg.comp (pdD j)))

/-- Its PCP half, in runs of blocks. -/
def pBlocks (j i : ℕ) : PolyTimeFun Data Blocks :=
  blocksOfP.comp ((kD j).pair ((m'D j).pair (rightBP.comp ((qBits j i).pair
    (dimProg.comp (pdD j))))))

/-- Stage 1's argument: `((λ, μ, σ), n)`. -/
def argPar (j : ℕ) : PolyTimeFun Data Data := ap₂ treePair (lmsD j) (inp j 0)

/-- A marginal call's argument, after `j` stages: the input sampler's program and the query
`(n, marginal w (ℓ + 1) z)` at the oracle half `z` of the question in field `i`. -/
def argMarg (j i : ℕ) (w : Player) : PolyTimeFun Data Data :=
  ap₂ treePair (spD j) (ap₂ treePair (inp j 0) (encoded.comp ((const (1 : ℕ)).pair
    ((const w).pair ((const (ℓ + 1)).pair ((oBits j i).pair (const ([] : BitStr))))))))

/-- The answer blocks of the answer in field `ia`, parsed at the type in field `it`. -/
def aBlocks (j it ia : ℕ) : PolyTimeFun Data (List BitStr) :=
  let m := fst.comp (snd.comp ((SAT.ArrayProg.getD default).comp ((const 0).pair
    ((map readDesc).comp (rawListP.comp (treeTail.comp (treeTail.comp (pdD j))))))))
  snd.comp (parseBP.comp ((kD j).pair ((cntP.comp ((m.pair (m'D j)).pair
    (snd.comp ((readFinite : PolyTimeFun Data ArTy).comp (inp j it))))).pair
    (readBits.comp (if ia = 5 then inp j ia else inpLast j)))))

/-- A game check's argument, after `j` stages (`j = 6, 7`): the PCP verifier's input on the
question in field `i`, the answer in field `ia` and the marginals `rA`, `rB` stages back. -/
def argVer (j i it ia rA rB : ℕ) : PolyTimeFun Data Data :=
  let qt := res (j - 2)
  let nat (f : PolyTimeFun Data Data) := encoded.comp (readNat.comp f)
  let bits (f : PolyTimeFun Data Data) := encoded.comp (readBits.comp f)
  ap₂ treePair (ap₂ treePair
      (ap₂ treePair (dpD j) (ap₂ treePair (nat (inp j 0)) (ap₂ treePair (nat (treeTail.comp qt))
        (ap₂ treePair (nat (treeHead.comp qt)) (nat (treeTail.comp (treeTail.comp (lmsD j))))))))
      (ap₂ treePair (bits (res rA)) (bits (res rB))))
    (ap₂ treePair (encoded.comp (fst.comp (pBlocks j i))) (encoded.comp (aBlocks j it ia)))

/-- The verdict's reader, after the eight stages. -/
def readV : PolyTimeFun Data VerdictIn :=
  let descs := (map readDesc).comp (rawListP.comp (treeTail.comp (treeTail.comp (pdD 8))))
  ((kD 8).pair ((m'D 8).pair descs)).pair
    (((rawTruthProg.comp (res 1)).pair (rawTruthProg.comp (res 0))).pair
      ((((readFinite : PolyTimeFun Data ArTy).comp (inp 8 1)).pair
        ((readFinite : PolyTimeFun Data ArTy).comp (inp 8 3))).pair
        (((pBlocks 8 2).pair (pBlocks 8 4)).pair
          ((readBits.comp (inp 8 5)).pair (readBits.comp (inpLast 8))))))

/-- **The core of the answer-reduced decider**, on `((S̄, D̄, λ, μ, σ), (n, u, x, v, y, a, b))`. -/
def core : Prog :=
  seqProg (stg (argPar 0) (ParRoutine.core PD)) <|
  seqProg (stg (argPar 1) budCore) <|
  seqProg (stg (argMarg ℓ 2 2 .alice) selfUniversal.univ) <|
  seqProg (stg (argMarg ℓ 3 2 .bob) selfUniversal.univ) <|
  seqProg (stg (argMarg ℓ 4 4 .alice) selfUniversal.univ) <|
  seqProg (stg (argMarg ℓ 5 4 .bob) selfUniversal.univ) <|
  seqProg (stg (argVer 6 2 1 5 3 2) PD.verify.code) <|
  seqProg (stg (argVer 7 4 3 6 2 1) PD.verify.code) (verdictP.comp readV).code

theorem core_closed : (core PD ℓ).WellScoped 1 := by
  have hu := selfUniversal.closed
  have hv := PD.verify.closed
  exact seqProg_closed (stg_closed _ (ParRoutine.core_closed PD)) <|
    seqProg_closed (stg_closed _ budCore_closed) <|
    seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
    seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
    seqProg_closed (stg_closed _ hv) <| seqProg_closed (stg_closed _ hv) (PolyTimeFun.closed _)

end Stages

/-! ## The run -/

section Run

variable (PD : PcpDecider) (ℓ : ℕ) (sp dp : Prog) (lam mu sigma n : ℕ) (u v : ArTy)
  (x y a b : BitStr)

/-- The core's input. -/
def ctx0 : Data := .cons (encode (sp, dp, lam, mu, sigma)) (encode (n, u, x, v, y, a, b))

/-- The width of the PCP half at index `n`. -/
abbrev dB : Unary := unary (pcpDim (arPar PD lam mu sigma n) * (arPar PD lam mu sigma n).k)

theorem dimProg_pd' : dimProg ((family PD lam mu sigma).pd n) = dB PD lam mu sigma n := by
  have h := (family PD lam mu sigma).dimProg_pd n
  rw [← unary_length (dimProg _), h]
  rfl

/-- A marginal query at the oracle half of `z`. -/
def margQ (w : Player) (z : BitStr) : Data :=
  .cons (encode sp) (encode (n, Sampler.Query.marginal w (ℓ + 1)
    (leftBP (z, dB PD lam mu sigma n))))

variable (rxA rxB ryA ryB : Data)

/-- The PCP half of a question, in runs of blocks. -/
def pBl (z : BitStr) : Blocks :=
  blocksOf (unary (arPar PD lam mu sigma n).k) (unary (arPar PD lam mu sigma n).m')
    (rightBP (z, dB PD lam mu sigma n))

/-- The parse of an answer into blocks, at a type. -/
def aBl (t : ArTy) (s : BitStr) : List BitStr :=
  (parseBP (unary (arPar PD lam mu sigma n).k, unary (cntB (arPar PD lam mu sigma n).m
    (arPar PD lam mu sigma n).m' t.2), s)).2

/-- A game check's verdict. -/
def chkV (rA rB : Data) (z : BitStr) (t : ArTy) (s : BitStr) : Bool :=
  PD.verify (pcpInput dp n (tPcp lam mu n) (arQ lam mu n) sigma
    (readBits rA) (readBits rB) (pBl PD lam mu sigma n z).1 (aBl PD lam mu sigma n t s))

/-- The contexts after each stage. -/
def ctx1 : Data := .cons ((family PD lam mu sigma).pd n) (ctx0 sp dp lam mu sigma n u v x y a b)
def ctx2 : Data := .cons (encode (arQ lam mu n, tPcp lam mu n))
  (ctx1 PD sp dp lam mu sigma n u v x y a b)
def ctx6 : Data := .cons ryB (.cons ryA (.cons rxB (.cons rxA
  (ctx2 PD sp dp lam mu sigma n u v x y a b))))
def ctx7 : Data := .cons (encode (chkV PD dp lam mu sigma n rxA rxB x u a))
  (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB)
def ctx8 : Data := .cons (encode (chkV PD dp lam mu sigma n ryA ryB y v b))
  (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB)

theorem pd_heads : readU (treeHead ((family PD lam mu sigma).pd n)) =
      unary (arPar PD lam mu sigma n).k ∧
    readU (treeHead (treeTail ((family PD lam mu sigma).pd n))) =
      unary (arPar PD lam mu sigma n).m' ∧
    (rawListP (treeTail (treeTail ((family PD lam mu sigma).pd n)))).map readDesc =
      List.ofFn ((family PD lam mu sigma).desc n) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [PcpFamily.pd, encode_prod, treeHead_cons, readU_encode]; rfl
  · simp only [PcpFamily.pd, encode_prod, treeHead_cons, treeTail_cons, readU_encode]; rfl
  · simp only [PcpFamily.pd, encode_prod, treeTail_cons, rawListP, ofEncodeEq_apply,
      rawList_encode, List.map_map]
    conv_rhs => rw [← List.map_id (List.ofFn _)]
    apply List.map_congr_left
    intro d _
    exact readDesc_encode d

theorem descs_m : ((List.ofFn ((family PD lam mu sigma).desc n)).getD 0 default).2.1 =
    unary (arPar PD lam mu sigma n).m := by
  rw [show (0 : ℕ) = ((0 : Fin 6) : ℕ) from rfl, getD_desc, PcpFamily.desc_lt _ _ 0 (by decide)]
  rfl

theorem argPar_zero : argPar 0 (ctx0 sp dp lam mu sigma n u v x y a b) =
    .cons (encode (lam, mu, sigma)) (encode n) := by
  simp [argPar, lmsD, hdat, inp, ctx0, encode_prod]

theorem argPar_one : argPar 1 (ctx1 PD sp dp lam mu sigma n u v x y a b) =
    .cons (encode (lam, mu, sigma)) (encode n) := by
  simp [argPar, lmsD, hdat, inp, ctx1, ctx0, encode_prod]

theorem pdD_eq {j : ℕ} (d : Data) (h : pdD j d = (family PD lam mu sigma).pd n) :
    kD j d = unary (arPar PD lam mu sigma n).k ∧ m'D j d = unary (arPar PD lam mu sigma n).m' ∧
      dimProg (pdD j d) = dB PD lam mu sigma n := by
  obtain ⟨h1, h2, -⟩ := pd_heads PD lam mu sigma n
  simp only [kD, m'D, comp_apply, h, h1, h2, dimProg_pd', and_self]

theorem margArg_eq (j i : ℕ) (w : Player) (d : Data) (z : BitStr)
    (hpd : pdD j d = (family PD lam mu sigma).pd n) (hsp : spD j d = encode sp)
    (hn : inp j 0 d = encode n) (hz : inp j i d = encode z) :
    argMarg ℓ j i w d = margQ PD ℓ sp lam mu sigma n w z := by
  obtain ⟨-, -, hdim⟩ := pdD_eq PD lam mu sigma n d hpd
  simp only [argMarg, oBits, qBits, ap₂_apply, treePair_apply, comp_apply, pair_apply,
    const_apply, encoded_apply, hsp, hn, hz, readBits_encode, hdim, margQ, encode_prod]
  rfl

theorem aBlocks_eq (j it ia : ℕ) (d : Data) (t : ArTy) (s : BitStr)
    (hpd : pdD j d = (family PD lam mu sigma).pd n) (ht : inp j it d = encode t)
    (hs : (if ia = 5 then inp j ia else inpLast j) d = encode s) :
    aBlocks j it ia d = aBl PD lam mu sigma n t s := by
  obtain ⟨hk, -, -⟩ := pdD_eq PD lam mu sigma n d hpd
  obtain ⟨-, hm', hds⟩ := pd_heads PD lam mu sigma n
  have hs' : readBits ((if ia = 5 then inp j ia else inpLast j) d) = s := by
    rw [hs, readBits_encode]
  simp only [aBlocks, comp_apply, pair_apply, snd_apply, fst_apply, const_apply, hk,
    SAT.ArrayProg.getD_apply, map_apply, hpd, hds, descs_m, ht, readFinite_encode, cntP_apply,
    length_unary, hs', aBl]
  simp only [m'D, comp_apply, hpd, hm', length_unary]

theorem pBlocks_eq (j i : ℕ) (d : Data) (z : BitStr)
    (hpd : pdD j d = (family PD lam mu sigma).pd n) (hz : inp j i d = encode z) :
    pBlocks j i d = pBl PD lam mu sigma n z := by
  obtain ⟨hk, hm', hdim⟩ := pdD_eq PD lam mu sigma n d hpd
  simp only [pBlocks, comp_apply, pair_apply, hk, hm', qBits, hz, readBits_encode, hdim,
    blocksOfP_apply, pBl]

theorem argVer_eq (j i it ia rA rB : ℕ) (d RA RB : Data) (z : BitStr) (t : ArTy) (s : BitStr)
    (hpd : pdD j d = (family PD lam mu sigma).pd n) (hdp : dpD j d = encode dp)
    (hn : inp j 0 d = encode n)
    (hqt : res (j - 2) d = encode (arQ lam mu n, tPcp lam mu n))
    (hσ : treeTail (treeTail (lmsD j d)) = encode sigma) (hA : res rA d = RA) (hB : res rB d = RB)
    (hz : inp j i d = encode z) (ht : inp j it d = encode t)
    (hs : (if ia = 5 then inp j ia else inpLast j) d = encode s) :
    argVer j i it ia rA rB d = encode (pcpInput dp n (tPcp lam mu n)
      (arQ lam mu n) sigma (readBits RA) (readBits RB) (pBl PD lam mu sigma n z).1
      (aBl PD lam mu sigma n t s)) := by
  rw [argVer]
  simp only [ap₂_apply, treePair_apply, comp_apply, encoded_apply, hdp, hn, hqt, hσ, hA, hB,
    readNat_encode, encode_prod, treeHead_cons, treeTail_cons,
    pBlocks_eq PD lam mu sigma n j i d z hpd hz, aBlocks_eq PD lam mu sigma n j it ia d t s hpd ht hs,
    fst_apply, pcpInput]

theorem ctx6_reads :
    pdD 6 (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = (family PD lam mu sigma).pd n ∧
    dpD 6 (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode dp ∧
    inp 6 0 (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode n ∧
    res 4 (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) =
      encode (arQ lam mu n, tPcp lam mu n) ∧
    treeTail (treeTail (lmsD 6 (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB))) =
      encode sigma ∧
    res 3 (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = rxA ∧
    res 2 (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = rxB ∧
    inp 6 2 (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode x ∧
    inp 6 1 (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode u ∧
    (if (5 : ℕ) = 5 then inp 6 5 else inpLast 6)
      (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode a := by
  simp [pdD, res, dpD, hdat, inp, lmsD, ctx6, ctx2, ctx1, ctx0, encode_prod]

theorem ctx7_reads :
    pdD 7 (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = (family PD lam mu sigma).pd n ∧
    dpD 7 (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode dp ∧
    inp 7 0 (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode n ∧
    res 5 (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) =
      encode (arQ lam mu n, tPcp lam mu n) ∧
    treeTail (treeTail (lmsD 7 (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB))) =
      encode sigma ∧
    res 2 (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = ryA ∧
    res 1 (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = ryB ∧
    inp 7 4 (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode y ∧
    inp 7 3 (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode v ∧
    (if (6 : ℕ) = 5 then inp 7 6 else inpLast 7)
      (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode b := by
  simp [pdD, res, dpD, hdat, inp, inpLast, lmsD, ctx7, ctx6, ctx2, ctx1, ctx0, encode_prod]

theorem readV_ctx8 : readV (ctx8 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) =
    ((unary (arPar PD lam mu sigma n).k, unary (arPar PD lam mu sigma n).m',
      List.ofFn ((family PD lam mu sigma).desc n)),
      (chkV PD dp lam mu sigma n rxA rxB x u a, chkV PD dp lam mu sigma n ryA ryB y v b), (u, v),
      (pBl PD lam mu sigma n x, pBl PD lam mu sigma n y), (a, b)) := by
  have hpd : pdD 8 (ctx8 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) =
      (family PD lam mu sigma).pd n := by
    simp [pdD, res, ctx8, ctx7, ctx6, ctx2, ctx1]
  obtain ⟨hk, hm', -⟩ := pdD_eq PD lam mu sigma n _ hpd
  obtain ⟨-, -, hds⟩ := pd_heads PD lam mu sigma n
  have hx : inp 8 2 (ctx8 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode x := by
    simp [inp, ctx8, ctx7, ctx6, ctx2, ctx1, ctx0, encode_prod]
  have hy : inp 8 4 (ctx8 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB) = encode y := by
    simp [inp, ctx8, ctx7, ctx6, ctx2, ctx1, ctx0, encode_prod]
  simp only [readV, pair_apply, comp_apply, hk, hm', map_apply, hpd, hds,
    pBlocks_eq PD lam mu sigma n 8 2 _ x hpd hx, pBlocks_eq PD lam mu sigma n 8 4 _ y hpd hy]
  simp only [res, inp, inpLast, ctx8, ctx7, ctx6, ctx2, ctx1, ctx0, encode_prod, comp_apply,
    tails_cons, tails_zero, treeHead_cons, treeTail_cons, readFinite_encode, rawTruthProg_encode_bool,
    readBits_encode]

/-- **The core's run**, given the input sampler's four runs. -/
theorem core_runs
    (hxA : ∃ t, selfUniversal.univ.Runs (margQ PD ℓ sp lam mu sigma n .alice x) rxA t)
    (hxB : ∃ t, selfUniversal.univ.Runs (margQ PD ℓ sp lam mu sigma n .bob x) rxB t)
    (hyA : ∃ t, selfUniversal.univ.Runs (margQ PD ℓ sp lam mu sigma n .alice y) ryA t)
    (hyB : ∃ t, selfUniversal.univ.Runs (margQ PD ℓ sp lam mu sigma n .bob y) ryB t) :
    ∃ t, (core PD ℓ).Runs (ctx0 sp dp lam mu sigma n u v x y a b)
      (encode (verdictP (readV (ctx8 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB)))) t := by
  have hu := selfUniversal.closed
  have hv := PD.verify.closed
  set X0 := ctx0 sp dp lam mu sigma n u v x y a b
  set X2 := ctx2 PD sp dp lam mu sigma n u v x y a b
  have r1 := stg_runs (argPar 0) (ParRoutine.core_closed PD) X0 _
    (by rw [argPar_zero]; exact parCore_runs PD lam mu sigma n)
  have r2 := stg_runs (argPar 1) budCore_closed (ctx1 PD sp dp lam mu sigma n u v x y a b) _
    (by rw [argPar_one]; exact budCore_runs lam mu sigma n)
  have r3 := stg_runs (argMarg ℓ 2 2 .alice) hu X2 rxA (by
    rw [margArg_eq PD ℓ sp lam mu sigma n 2 2 .alice X2 x (by simp [pdD, res, X2, ctx2, ctx1])
      (by simp [spD, hdat, X2, ctx2, ctx1, ctx0, encode_prod])
      (by simp [inp, X2, ctx2, ctx1, ctx0, encode_prod])
      (by simp [inp, X2, ctx2, ctx1, ctx0, encode_prod])]
    exact hxA)
  have r4 := stg_runs (argMarg ℓ 3 2 .bob) hu (.cons rxA X2) rxB (by
    rw [margArg_eq PD ℓ sp lam mu sigma n 3 2 .bob _ x (by simp [pdD, res, X2, ctx2, ctx1])
      (by simp [spD, hdat, X2, ctx2, ctx1, ctx0, encode_prod])
      (by simp [inp, X2, ctx2, ctx1, ctx0, encode_prod])
      (by simp [inp, X2, ctx2, ctx1, ctx0, encode_prod])]
    exact hxB)
  have r5 := stg_runs (argMarg ℓ 4 4 .alice) hu (.cons rxB (.cons rxA X2)) ryA (by
    rw [margArg_eq PD ℓ sp lam mu sigma n 4 4 .alice _ y (by simp [pdD, res, X2, ctx2, ctx1])
      (by simp [spD, hdat, X2, ctx2, ctx1, ctx0, encode_prod])
      (by simp [inp, X2, ctx2, ctx1, ctx0, encode_prod])
      (by simp [inp, X2, ctx2, ctx1, ctx0, encode_prod])]
    exact hyA)
  have r6 := stg_runs (argMarg ℓ 5 4 .bob) hu (.cons ryA (.cons rxB (.cons rxA X2))) ryB (by
    rw [margArg_eq PD ℓ sp lam mu sigma n 5 4 .bob _ y (by simp [pdD, res, X2, ctx2, ctx1])
      (by simp [spD, hdat, X2, ctx2, ctx1, ctx0, encode_prod])
      (by simp [inp, X2, ctx2, ctx1, ctx0, encode_prod])
      (by simp [inp, X2, ctx2, ctx1, ctx0, encode_prod])]
    exact hyB)
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10⟩ :=
    ctx6_reads PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB
  have r7 := stg_runs (argVer 6 2 1 5 3 2) hv (ctx6 PD sp dp lam mu sigma n u v x y a b rxA rxB
    ryA ryB) (encode (chkV PD dp lam mu sigma n rxA rxB x u a)) (by
      rw [argVer_eq PD dp lam mu sigma n 6 2 1 5 3 2 _ rxA rxB x u a e1 e2 e3 e4 e5 e6 e7 e8 e9 e10]
      obtain ⟨t, -, ht⟩ := PD.verify.computes (pcpInput dp n (tPcp lam mu n)
        (arQ lam mu n) sigma (readBits rxA) (readBits rxB) (pBl PD lam mu sigma n x).1
        (aBl PD lam mu sigma n u a))
      exact ⟨t, ht⟩)
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10⟩ :=
    ctx7_reads PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB
  have r8 := stg_runs (argVer 7 4 3 6 2 1) hv (ctx7 PD sp dp lam mu sigma n u v x y a b rxA rxB
    ryA ryB) (encode (chkV PD dp lam mu sigma n ryA ryB y v b)) (by
      rw [argVer_eq PD dp lam mu sigma n 7 4 3 6 2 1 _ ryA ryB y v b f1 f2 f3 f4 f5 f6 f7 f8 f9 f10]
      obtain ⟨t, -, ht⟩ := PD.verify.computes (pcpInput dp n (tPcp lam mu n)
        (arQ lam mu n) sigma (readBits ryA) (readBits ryB) (pBl PD lam mu sigma n y).1
        (aBl PD lam mu sigma n v b))
      exact ⟨t, ht⟩)
  obtain ⟨t9, -, r9⟩ := (verdictP.comp readV).computes
    (ctx8 PD sp dp lam mu sigma n u v x y a b rxA rxB ryA ryB)
  have hc := PolyTimeFun.closed (verdictP.comp readV)
  exact seq_runs (seqProg_closed (stg_closed _ budCore_closed) <|
      seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hv) <| seqProg_closed (stg_closed _ hv) hc) r1 <|
    seq_runs (seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hv) <| seqProg_closed (stg_closed _ hv) hc) r2 <|
    seq_runs (seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hv) <|
      seqProg_closed (stg_closed _ hv) hc) r3 <|
    seq_runs (seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hv) <| seqProg_closed (stg_closed _ hv) hc) r4 <|
    seq_runs (seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hv) <|
      seqProg_closed (stg_closed _ hv) hc) r5 <|
    seq_runs (seqProg_closed (stg_closed _ hv) <| seqProg_closed (stg_closed _ hv) hc) r6 <|
    seq_runs (seqProg_closed (stg_closed _ hv) hc) r7 <|
    seq_runs hc r8 ⟨t9, r9⟩

end Run

/-! ## The typed decider and its acceptance law -/

section Law

variable (PD : PcpDecider) {ℓ : ℕ} (V : Verifier (ℓ + 1)) (lam mu sigma : ℕ)

/-- **The typed answer-reduced decider** of `V` at the parameters `(λ, μ, σ)`. -/
def typedDecider : CL.Detyping.TypedDecider ArTy where
  prog := hardcode (core PD ℓ) (encode (V.sampler.prog, V.decider.prog, lam, mu, sigma))
  closed := hardcode_wellScoped (core_closed PD ℓ) _

variable (n : ℕ)

local notation "F" => family PD lam mu sigma

theorem leftBP_toBits (z : Fin (dim V n ((F).par n)) → 𝔽₂) :
    leftBP (toBits z, dB PD lam mu sigma n) = toBits (oraclePart V n ((F).par n) z) := by
  rw [leftBP_apply, length_toBits, length_unary, oraclePart, ← take_toBits]
  congr 1
  simp [dim, family]

theorem rightBP_toBits (z : Fin (dim V n ((F).par n)) → 𝔽₂) :
    rightBP (toBits z, dB PD lam mu sigma n) =
      flatBits ((F).par n) ((F).hk n) (pcpPart V n ((F).par n) ((F).hk n) z) := by
  rw [rightBP_apply, length_toBits, length_unary, pcpPart, ← toBits_pcp]
  simp only [LinearEquiv.apply_symm_apply]
  rw [show dim V n ((F).par n) - pcpDim (arPar PD lam mu sigma n) *
      (arPar PD lam mu sigma n).k = V.sampler.dim n by simp [dim, family], drop_toBits]

theorem pBl_toBits (z : Fin (dim V n ((F).par n)) → 𝔽₂) :
    pBl PD lam mu sigma n (toBits z) =
      blocksV ((F).hk n) ((F).par n) (pcpPart V n ((F).par n) ((F).hk n) z) := by
  rw [pBl, show arPar PD lam mu sigma n = (F).par n from rfl, rightBP_toBits,
    blocksOf_flatBits]
  rfl

/-- The input sampler's full marginal at the oracle half, in bits. -/
theorem margBits_oracle (w : Player) (z : Fin (dim V n ((F).par n)) → 𝔽₂) :
    OracleDecider.margBits V.sampler n (ℓ + 1) w (toBits (oraclePart V n ((F).par n) z)) =
      toBits ((V.sampler.cl n w).eval (oraclePart V n ((F).par n) z)) := by
  simp [OracleDecider.margBits]

/-- The input sampler's runs on the marginal queries at a question's oracle half. -/
theorem margQ_runs (w : Player) (z : Fin (dim V n ((F).par n)) → 𝔽₂) :
    ∃ t, selfUniversal.univ.Runs (margQ PD ℓ V.sampler.prog lam mu sigma n w (toBits z))
      (encode (toBits ((V.sampler.cl n w).eval (oraclePart V n ((F).par n) z)))) t := by
  rw [margQ, leftBP_toBits, ← margBits_oracle]
  exact OracleDecider.univ_marginal V.sampler n (ℓ + 1) (by omega) le_rfl w _ (length_toBits _)

/-- The game check of the typed game at index `n`. -/
abbrev chk : (Fin (V.sampler.dim n) → 𝔽₂) → (Fin ((F).par n).m' → Fq ((F).par n) ((F).hk n)) →
    (Fin (((F).par n).m' + 6) → Fq ((F).par n) ((F).hk n)) → Bool :=
  gameCheck V n ((F).par n) ((F).hk n) PD V.decider.prog (tPcp lam mu n)
    (arQ lam mu n) sigma

/-- **The game check's verdict is the game check**, on a parsed `Point_6` answer. -/
theorem chkV_eq (t : ArTy) (z : Fin (dim V n ((F).par n)) → 𝔽₂) (s : BitStr)
    (u' : Ans ((F).par n) (Fq ((F).par n) ((F).hk n)))
    (hs : parse (fld ((F).par n) ((F).hk n)) t.2 s = some u') (ht : chkPlan t = true) :
    chkV PD V.decider.prog lam mu sigma n
        (encode (toBits ((V.sampler.cl n .alice).eval (oraclePart V n ((F).par n) z))))
        (encode (toBits ((V.sampler.cl n .bob).eval (oraclePart V n ((F).par n) z)))) (toBits z) t s =
      chk PD V lam mu sigma n (oraclePart V n ((F).par n) z)
        ((regs6 ((F).par n)).ptOf (pcpPart V n ((F).par n) ((F).hk n) z)) (vals6 u') := by
  simp only [chkPlan, decide_eq_true_eq] at ht
  obtain ⟨-, h5, hpt⟩ := ht
  have hfmt := ansFmt_of_parse _ hs
  rw [parse_eq] at hs
  rcases hA : parseB ((F).par n).k (cnt ((F).par n) t.2) s with _ | A <;> rw [hA] at hs
  · cases hs
  obtain ⟨hAl, hAw⟩ := parseB_spec hA
  simp only [Option.map_some, Option.some.injEq] at hs
  have hAu : ansB ((F).hk n) u' = A := by rw [← hs]; exact ansB_ofElems _ _ A hAl hAw
  have ht2 : t.2 = (t.2.1, .point) := by rw [← hpt]
  rw [ht2] at hfmt
  obtain ⟨av, -, hav, hv6, -⟩ := ansB_val6 ((F).hk n) h5 hfmt
  have hbl : aBl PD lam mu sigma n t s = (fld ((F).par n) ((F).hk n)).vecBits (vals6 u') := by
    have := (parseBP_apply (unary (arPar PD lam mu sigma n).k)
      (unary (cntB (arPar PD lam mu sigma n).m (arPar PD lam mu sigma n).m' t.2)) s).2 A
    simp only [length_unary, ← cnt_eq] at this
    rw [aBl, (parseBP_apply _ _ _).1, this hA, ← hAu, hav, hv6]
  simp only [chkV, readBits_encode, hbl, pBl_toBits, blocksV, chk, gameCheck]
  rfl

/-- **The acceptance law**: on questions of the typed game and any answers, the typed
answer-reduced decider accepts exactly when the typed predicate does. -/
theorem accepts_iff (u v : ArTy) (x y : Fin (dim V n ((F).par n)) → 𝔽₂) {B : ℕ}
    (a b : Verifier.Answers B) :
    (typedDecider PD V lam mu sigma).Accepts n u (toBits x) v (toBits y) a.1 b.1 ↔
      typedPred V n ((F).par n) ((F).hk n) ((F).sel n) ((F).sel' n)
        (chk PD V lam mu sigma n) B (u, x) (v, y) a b = true := by
  set rxA := encode (toBits ((V.sampler.cl n .alice).eval (oraclePart V n ((F).par n) x)))
  set rxB := encode (toBits ((V.sampler.cl n .bob).eval (oraclePart V n ((F).par n) x)))
  set ryA := encode (toBits ((V.sampler.cl n .alice).eval (oraclePart V n ((F).par n) y)))
  set ryB := encode (toBits ((V.sampler.cl n .bob).eval (oraclePart V n ((F).par n) y)))
  obtain ⟨t, hrun⟩ := core_runs PD ℓ V.sampler.prog V.decider.prog lam mu sigma n u v (toBits x)
    (toBits y) a.1 b.1 rxA rxB ryA ryB (margQ_runs PD V lam mu sigma n .alice x)
    (margQ_runs PD V lam mu sigma n .bob x) (margQ_runs PD V lam mu sigma n .alice y)
    (margQ_runs PD V lam mu sigma n .bob y)
  have hverdict : verdictP (readV (ctx8 PD V.sampler.prog V.decider.prog lam mu sigma n u v
      (toBits x) (toBits y) a.1 b.1 rxA rxB ryA ryB)) =
      typedPred V n ((F).par n) ((F).hk n) ((F).sel n) ((F).sel' n)
        (chk PD V lam mu sigma n) B (u, x) (v, y) a b := by
    rw [readV_ctx8, verdictP_apply, pBl_toBits, pBl_toBits]
    refine (verdictB_eq (F) n (chk PD V lam mu sigma n)
      (u, oraclePart V n ((F).par n) x, pcpPart V n ((F).par n) ((F).hk n) x)
      (v, oraclePart V n ((F).par n) y, pcpPart V n ((F).par n) ((F).hk n) y) a.1 b.1 _ _
      (fun u' hu' hp => chkV_eq PD V lam mu sigma n u x a.1 u' hu' hp)
      (fun v' hv' hq => chkV_eq PD V lam mu sigma n v y b.1 v' hv' hq)).trans ?_
    unfold typedPred
    rcases parse (fld ((F).par n) ((F).hk n)) u.2 a.1 with _ | u' <;>
      rcases parse (fld ((F).par n) ((F).hk n)) v.2 b.1 with _ | v' <;> rfl
  rw [← hverdict]
  constructor
  · rintro ⟨time, hr⟩
    obtain ⟨t', -, hr'⟩ := hardcode_time_rev (core_closed PD ℓ) hr
    have := (Eval.deterministic hr' hrun).1
    exact (encode_injective this).symm
  · intro h
    rw [h] at hrun
    exact ⟨_, hardcode_time (core_closed PD ℓ) hrun⟩

/-! ## Totality -/

theorem argMarg_general (j i : ℕ) (w : Player) (d : Data) (hsp : spD j d = encode V.sampler.prog)
    (hn : inp j 0 d = encode n) :
    argMarg ℓ j i w d = .cons (encode V.sampler.prog) (.cons (encode n)
      (encode ((1 : ℕ), w, ℓ + 1, oBits j i d, ([] : BitStr)))) := by
  simp only [argMarg, ap₂_apply, treePair_apply, comp_apply, pair_apply, const_apply,
    encoded_apply, hsp, hn]

theorem argVer_general (j i it ia rA rB : ℕ) (d : Data) (hdp : dpD j d = encode V.decider.prog) :
    argVer j i it ia rA rB d = encode (pcpInput V.decider.prog (readNat (inp j 0 d))
      (readNat (treeTail (res (j - 2) d))) (readNat (treeHead (res (j - 2) d)))
      (readNat (treeTail (treeTail (lmsD j d)))) (readBits (res rA d)) (readBits (res rB d))
      (pBlocks j i d).1 (aBlocks j it ia d)) := by
  rw [argVer]
  simp only [ap₂_apply, treePair_apply, comp_apply, encoded_apply, hdp, fst_apply, pcpInput,
    encode_prod]

/-- A marginal call halts, whatever its query. -/
theorem univ_marg_halts (q : Data) :
    ∃ r t, selfUniversal.univ.Runs (.cons (encode V.sampler.prog) (.cons (encode n) q)) r t := by
  obtain ⟨r, t, h⟩ := V.sampler.halts n q
  obtain ⟨t', -, h'⟩ := selfUniversal.time_le _ _ _ _ h
  exact ⟨r, t', h'⟩

/-- **The typed answer-reduced decider halts on every input** `(n, …)`. -/
theorem total : (typedDecider PD V lam mu sigma).Total := by
  intro n d
  have hu := selfUniversal.closed
  have hv := PD.verify.closed
  set H : Data := encode (V.sampler.prog, V.decider.prog, lam, mu, sigma)
  set X0 : Data := .cons H (.cons (encode n) d)
  have r1 := stg_runs (argPar 0) (ParRoutine.core_closed PD) X0 _ (by
    rw [show argPar 0 X0 = .cons (encode (lam, mu, sigma)) (encode n) by
      simp [argPar, lmsD, hdat, inp, X0, H, encode_prod]]
    exact parCore_runs PD lam mu sigma n)
  set X1 : Data := .cons ((family PD lam mu sigma).pd n) X0
  have r2 := stg_runs (argPar 1) budCore_closed X1 _ (by
    rw [show argPar 1 X1 = .cons (encode (lam, mu, sigma)) (encode n) by
      simp [argPar, lmsD, hdat, inp, X1, X0, H, encode_prod]]
    exact budCore_runs lam mu sigma n)
  set X2 : Data := .cons (encode (arQ lam mu n, tPcp lam mu n)) X1
  obtain ⟨q3, e3⟩ : ∃ q, argMarg ℓ 2 2 .alice X2 = .cons (encode V.sampler.prog) (.cons (encode n) q) :=
    ⟨_, argMarg_general V n 2 2 .alice X2 (by simp [spD, hdat, X2, X1, X0, H, encode_prod])
      (by simp [inp, X2, X1, X0])⟩
  obtain ⟨rxA, t3, h3⟩ := univ_marg_halts V n q3
  have r3 := stg_runs (argMarg ℓ 2 2 .alice) hu X2 rxA (by rw [e3]; exact ⟨t3, h3⟩)
  set X3 : Data := .cons rxA X2
  obtain ⟨q4, e4⟩ : ∃ q, argMarg ℓ 3 2 .bob X3 = .cons (encode V.sampler.prog) (.cons (encode n) q) :=
    ⟨_, argMarg_general V n 3 2 .bob X3 (by simp [spD, hdat, X3, X2, X1, X0, H, encode_prod])
      (by simp [inp, X3, X2, X1, X0])⟩
  obtain ⟨rxB, t4, h4⟩ := univ_marg_halts V n q4
  have r4 := stg_runs (argMarg ℓ 3 2 .bob) hu X3 rxB (by rw [e4]; exact ⟨t4, h4⟩)
  set X4 : Data := .cons rxB X3
  obtain ⟨q5, e5⟩ : ∃ q, argMarg ℓ 4 4 .alice X4 = .cons (encode V.sampler.prog) (.cons (encode n) q) :=
    ⟨_, argMarg_general V n 4 4 .alice X4 (by simp [spD, hdat, X4, X3, X2, X1, X0, H, encode_prod])
      (by simp [inp, X4, X3, X2, X1, X0])⟩
  obtain ⟨ryA, t5, h5⟩ := univ_marg_halts V n q5
  have r5 := stg_runs (argMarg ℓ 4 4 .alice) hu X4 ryA (by rw [e5]; exact ⟨t5, h5⟩)
  set X5 : Data := .cons ryA X4
  obtain ⟨q6, e6⟩ : ∃ q, argMarg ℓ 5 4 .bob X5 = .cons (encode V.sampler.prog) (.cons (encode n) q) :=
    ⟨_, argMarg_general V n 5 4 .bob X5
      (by simp [spD, hdat, X5, X4, X3, X2, X1, X0, H, encode_prod])
      (by simp [inp, X5, X4, X3, X2, X1, X0])⟩
  obtain ⟨ryB, t6, h6⟩ := univ_marg_halts V n q6
  have r6 := stg_runs (argMarg ℓ 5 4 .bob) hu X5 ryB (by rw [e6]; exact ⟨t6, h6⟩)
  set X6 : Data := .cons ryB X5
  obtain ⟨c7, e7⟩ : ∃ c : PcpInput, argVer 6 2 1 5 3 2 X6 = encode c :=
    ⟨_, argVer_general V 6 2 1 5 3 2 X6
      (by simp [dpD, hdat, X6, X5, X4, X3, X2, X1, X0, H, encode_prod])⟩
  have r7 := stg_runs (argVer 6 2 1 5 3 2) hv X6 _ (by
    rw [e7]; obtain ⟨t, -, h⟩ := PD.verify.computes c7; exact ⟨t, h⟩)
  set X7 : Data := .cons (encode (PD.verify c7)) X6
  obtain ⟨c8, e8⟩ : ∃ c : PcpInput, argVer 7 4 3 6 2 1 X7 = encode c :=
    ⟨_, argVer_general V 7 4 3 6 2 1 X7
      (by simp [dpD, hdat, X7, X6, X5, X4, X3, X2, X1, X0, H, encode_prod])⟩
  have r8 := stg_runs (argVer 7 4 3 6 2 1) hv X7 _ (by
    rw [e8]; obtain ⟨t, -, h⟩ := PD.verify.computes c8; exact ⟨t, h⟩)
  obtain ⟨t9, -, r9⟩ := (verdictP.comp readV).computes (.cons (encode (PD.verify c8)) X7)
  have hc := PolyTimeFun.closed (verdictP.comp readV)
  obtain ⟨t, h⟩ := seq_runs (seqProg_closed (stg_closed _ budCore_closed) <|
      seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hv) <| seqProg_closed (stg_closed _ hv) hc) r1 <|
    seq_runs (seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hv) <| seqProg_closed (stg_closed _ hv) hc) r2 <|
    seq_runs (seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hv) <|
      seqProg_closed (stg_closed _ hv) hc) r3 <|
    seq_runs (seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hu) <|
      seqProg_closed (stg_closed _ hv) <| seqProg_closed (stg_closed _ hv) hc) r4 <|
    seq_runs (seqProg_closed (stg_closed _ hu) <| seqProg_closed (stg_closed _ hv) <|
      seqProg_closed (stg_closed _ hv) hc) r5 <|
    seq_runs (seqProg_closed (stg_closed _ hv) <| seqProg_closed (stg_closed _ hv) hc) r6 <|
    seq_runs (seqProg_closed (stg_closed _ hv) hc) r7 <|
    seq_runs hc r8 ⟨t9, r9⟩
  exact ⟨_, _, hardcode_time (core_closed PD ℓ) h⟩

end Law

end MIPRE.AnswerReduction

end
end


