-- Prove2me | Definitions.hex_0d.hex_48.Def_NCTBatch132
-- name    : NCTBatch132
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:33:59.741824+00:00
-- url     : https://prove2.me/theorems/0d48cfab-8f55-5a9f-953b-1a2180b3134e
-- title:
--   Length and constraint programs for repeated tests
-- statement:
--   The repeated verifier computes the lengths of its answer blocks and forms the concatenated system of constraints. The program specifications identify each coordinate with the corresponding original check.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Repeat/LpSpec.lean
--   Companion modules in the same revision include MIPRE.Tailored.Repeat.LenProg, MIPRE.Tailored.Repeat.LpProg.

import Definitions.hex_64.hex_48.Def_NCTBatch061
import Definitions.hex_81.hex_69.Def_NCTBatch092
import Definitions.hex_67.hex_1e.Def_NCTBatch114
import Definitions.hex_fc.hex_da.Def_NCTBatch121
import Definitions.hex_d5.hex_51.Def_NCTSof14

/- MIPRE.Tailored.Repeat.LenProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# The repeated answer-length calculator

The answer-length calculator of the repeated tailored verifier (issue #280, P2b), on
`(n, x, κ)`, with the input sampler `S̄` and calculator `L̄` and the parameters `(λ, τ)` stored:

1. ask `S̄` for the dimension `s = s(n)`, and put it in unary;
2. compute `k = k(n) = Repetition.reps λ τ n` in unary (`dimProg` on `1`, then to unary);
3. cut `x` into its `k` blocks of `s` bits, and run `L̄` on `(n, xᵢ, κ')` for every block and
   both kinds `κ'`;
4. output the concatenation of the outputs at the kind `κ`, whose length is the sum of the
   coordinates' lengths.

It runs `L̄` on both kinds so that it halts only where every coordinate has both its lengths
(`RepSpec.good_of_len`). Every stage between the calls is a `PolyTimeFun`; the calls go through
`Calls.mapCall`.
-/

namespace MIPRE.Tailored.RepProg

open Cost Cost.Data Cost.Prog Cost.PolyTimeFun CL Calls Polynomial

theorem rawList_eq_spineList : ∀ d : Data, Detyping.Program.rawList d = spineList d
  | .nil => rfl
  | .cons a b => by simp [Detyping.Program.rawList, rawList_eq_spineList b]

/-! ## The stages -/

/-- The stored data of the calculator: `(S̄, L̄, λ, τ)`. -/
abbrev LenPar : Type := Prog × Prog × ℕ × ℕ

/-- The input of the core: the stored data and `(n, d)`. -/
abbrev LenIn : Type := LenPar × ℕ × Data

/-- The dimension query `(n, dimension)`. -/
noncomputable def dimQueryF {ι : Type} [SizedEncoding ι] (nF : PolyTimeFun ι ℕ) :
    PolyTimeFun ι Data :=
  Detyping.Program.encoded.comp (nF.pair (const CL.Sampler.Query.dimension))

/-- Stage 1: the call to `S̄` on the dimension query. -/
noncomputable def lenA : PolyTimeFun LenIn (LenIn × (Prog × List Data)) :=
  (PolyTimeFun.id _).pair ((fst.comp fst).pair (listOf [dimQueryF (fst.comp snd)]))

@[simp] theorem lenA_apply (a : LenIn) :
    lenA a = (a, (a.1.1, [encode (a.2.1, CL.Sampler.Query.dimension)])) := rfl

/-- Stage 2: read the dimension. -/
noncomputable def lenB : PolyTimeFun (LenIn × List Data) (LenIn × ℕ) :=
  fst.pair (Detyping.Program.readNat.comp ((headD Data.nil).comp snd))

@[simp] theorem lenB_apply (p : LenIn × List Data) :
    lenB p = (p.1, Detyping.Program.readNat (p.2.headD .nil)) := rfl

/-- Stage 3: the input of `dimProg` computing `k = 2^{τ(|λ| + |n|)} · 1`. -/
noncomputable def lenC : PolyTimeFun (LenIn × Unary) ((LenIn × Unary) × (ℕ × ℕ × ℕ × ℕ)) :=
  (PolyTimeFun.id _).pair ((const 1).pair ((fst.comp (snd.comp (snd.comp fst))).comp fst |>.pair
    ((fst.comp (snd.comp fst)).pair ((snd.comp (snd.comp (snd.comp fst))).comp fst))))

@[simp] theorem lenC_apply (a : LenIn) (us : Unary) :
    lenC (a, us) = ((a, us), (1, a.1.2.2.1, a.2.1, a.1.2.2.2)) := rfl

/-- The query to `L̄` at a block and a kind: `(n, xᵢ, κ)`. -/
noncomputable def lenQueryF (κ : Bool) : PolyTimeFun (BitStr × ℕ) Data :=
  Detyping.Program.encoded.comp (snd.pair (fst.pair (const κ)))

@[simp] theorem lenQueryF_apply (κ : Bool) (p : BitStr × ℕ) :
    lenQueryF κ p = encode (p.2, p.1, κ) := rfl

/-- The queries to `L̄`: every block at `false`, then every block at `true`. -/
def lenQueries (n : ℕ) (bl : List BitStr) : List Data :=
  bl.map (fun xi => encode (n, xi, false)) ++ bl.map (fun xi => encode (n, xi, true))

/-- The question and the kind read off the datum `d = (x, κ)`. -/
noncomputable def readQ (d : Data) : BitStr := Detyping.Program.readBits (treeHead d)

noncomputable def readK (d : Data) : Bool :=
  Detyping.Program.rawTruthProg (treeTail d)

/-- Stage 4: the blocks of `x` and the queries to `L̄`; the context is `(κ, k)`. -/
noncomputable def lenD : PolyTimeFun ((LenIn × Unary) × Unary) ((Bool × Unary) × (Prog × List Data)) :=
  congr
    (((Detyping.Program.rawTruthProg.comp (treeTail.comp
        (snd.comp (snd.comp (fst.comp fst))))).pair snd).pair
      ((fst.comp (snd.comp (fst.comp (fst.comp fst)))).pair
        (append.comp
          (((mapWith (lenQueryF false)).comp ((blocksF.comp
              (((Detyping.Program.readBits.comp (treeHead.comp
                (snd.comp (snd.comp (fst.comp fst))))).pair (snd.comp fst)).pair snd)).pair
              (fst.comp (snd.comp (fst.comp fst))))).pair
            ((mapWith (lenQueryF true)).comp ((blocksF.comp
              (((Detyping.Program.readBits.comp (treeHead.comp
                (snd.comp (snd.comp (fst.comp fst))))).pair (snd.comp fst)).pair snd)).pair
              (fst.comp (snd.comp (fst.comp fst)))))))))
    (fun p => ((readK p.1.1.2.2, p.2), (p.1.1.1.2.1,
      lenQueries p.1.1.2.1 (blocks (readQ p.1.1.2.2) p.1.2.length p.2.length))))
    (by
      rintro ⟨⟨⟨⟨sp, lp, lam, tau⟩, n, d⟩, us⟩, uk⟩
      simp [lenQueries, readQ, readK])

@[simp] theorem lenD_apply (p : (LenIn × Unary) × Unary) :
    lenD p = ((readK p.1.1.2.2, p.2), (p.1.1.1.2.1,
      lenQueries p.1.1.2.1 (blocks (readQ p.1.1.2.2) p.1.2.length p.2.length))) :=
  congr_apply _ _ _ _

/-- The output: the concatenation of the outputs at the kind `κ`. -/
def lenOut (κ : Bool) (k : ℕ) (rs : List Data) : List Data :=
  ((if κ then rs.drop k else rs.take k).map Detyping.Program.rawList).flatten

/-- Stage 5: the output. -/
noncomputable def lenE : PolyTimeFun ((Bool × Unary) × List Data) (List Data) :=
  congr (flattenF.comp ((map (ofEncodeEq Detyping.Program.rawList
      Detyping.Program.encode_rawList)).comp
    (PolyTimeFun.ite (fst.comp fst) (drop.comp (snd.pair (snd.comp fst)))
      (take.comp (snd.pair (snd.comp fst))))))
    (fun p => lenOut p.1.1 p.1.2.length p.2) (by
      rintro ⟨⟨κ, uk⟩, rs⟩
      cases κ <;> rfl)

@[simp] theorem lenE_apply (p : (Bool × Unary) × List Data) :
    lenE p = lenOut p.1.1 p.1.2.length p.2 := congr_apply _ _ _ _

/-! ## The program -/

/-- **The core of the repeated answer-length calculator**, on `((S̄, L̄, λ, τ), (n, d))`. -/
noncomputable def lenCore (univ : Prog) : Prog :=
  seq lenA.code (seq (withCtx (mapCall univ)) (seq lenB.code (seq (withCtx toUnaryProg)
    (seq lenC.code (seq (withCtx dimProg) (seq (withCtx toUnaryProg)
      (seq lenD.code (seq (withCtx (mapCall univ)) lenE.code))))))))

theorem lenCore_wellScoped {univ : Prog} (hU : univ.WellScoped 1) : (lenCore univ).WellScoped 1 :=
  seq_wellScoped lenA.closed (seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU))
    (seq_wellScoped lenB.closed (seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped)
      (seq_wellScoped lenC.closed (seq_wellScoped (withCtx_wellScoped dimProg_wellScoped)
        (seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped)
          (seq_wellScoped lenD.closed (seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU))
            lenE.closed))))))))

/-! ## The run -/

@[simp] theorem encode_list_data (l : List Data) : (encode l : Data) = list l := by
  rw [encode_list_eq_list]
  exact congrArg list (List.map_id l)

/-- The queries of the calculator to `L̄` at `(n, d)`, with dimension `s` and `k` coordinates. -/
noncomputable def lenQs (n : ℕ) (d : Data) (s k : ℕ) : List Data :=
  lenQueries n (blocks (readQ d) s k)

/-- The cost of the core, stage by stage, with the dimension query of cost at most `Td`, the
calls to `L̄` of cost at most `T`, and `Z` bounding the queries and results of the last loop. -/
noncomputable def lenCoreCost (sp lp : Prog) (lam tau n : ℕ) (d : Data) (s k Td T Z : ℕ)
    (rs : List Data) : ℕ :=
  let a : LenIn := ((sp, lp, lam, tau), n, d)
  let qd : Data := encode (n, CL.Sampler.Query.dimension)
  let qs := lenQs n d s k
  lenA.timeBound.eval (esize a) +
    ((encode a : Data).size + (Data.cons (encode sp) (list [qd])).size +
      mapCallCost 1 Td (encode sp : Data).size
        ((list [qd]).size + (list [(encode s : Data)]).size + 1) + 5) +
    lenB.timeBound.eval (esize (a, [(encode s : Data)])) +
    ((encode a : Data).size + (encode s : Data).size + toUnaryCost s + 5) +
    lenC.timeBound.eval (esize (a, unary s)) +
    ((encode (a, unary s) : Data).size + (encode ((1 : ℕ), lam, n, tau) : Data).size +
      (dimCost tau (Nat.size lam + Nat.size n) (esize lam) (esize n) (esize (1 : ℕ)) + 3) + 5) +
    ((encode (a, unary s) : Data).size + (encode k : Data).size + toUnaryCost k + 5) +
    lenD.timeBound.eval (esize ((a, unary s), unary k)) +
    ((encode (readK d, unary k) : Data).size + (Data.cons (encode lp) (list qs)).size +
      mapCallCost qs.length T (encode lp : Data).size Z + 5) +
    lenE.timeBound.eval (esize ((readK d, unary k), rs)) + 9

/-- **The run of the core**, from runs of the calls: the dimension query answered by `s`, and the
calls to `L̄` answered by `f`. -/
theorem lenCore_runsLe {univ : Prog} (hU : univ.WellScoped 1) (sp lp : Prog) (lam tau n : ℕ)
    (d : Data) (s : ℕ) {Td : ℕ}
    (hdim : RunsLe univ (.cons (encode sp) (encode (n, CL.Sampler.Query.dimension))) (encode s) Td)
    (f : Data → Data) (T Z : ℕ)
    (hf : ∀ q ∈ lenQs n d s (Repetition.reps lam tau n), RunsLe univ (.cons (encode lp) q) (f q) T)
    (hZ : (list (lenQs n d s (Repetition.reps lam tau n))).size +
      (list ((lenQs n d s (Repetition.reps lam tau n)).map f)).size + 1 ≤ Z) :
    RunsLe (lenCore univ) (encode (((sp, lp, lam, tau) : LenPar), n, d))
      (encode (lenOut (readK d) (Repetition.reps lam tau n)
        ((lenQs n d s (Repetition.reps lam tau n)).map f)))
      (lenCoreCost sp lp lam tau n d s (Repetition.reps lam tau n) Td T Z
        ((lenQs n d s (Repetition.reps lam tau n)).map f)) := by
  -- stage 1, the dimension query
  have h1 := RunsLe.withCtx (mapCall_wellScoped hU) (encode (((sp, lp, lam, tau) : LenPar), n, d))
    (RunsLe.mapCall hU (encode sp) [encode (n, CL.Sampler.Query.dimension)] (fun _ => encode s) Td
      _ (by simpa using hdim) le_rfl)
  -- stage 2, the dimension in unary
  obtain ⟨tu, htu, hu⟩ := toUnaryProg_runs s
  have h2 := RunsLe.withCtx toUnaryProg_wellScoped (encode (((sp, lp, lam, tau) : LenPar), n, d))
    ⟨tu, htu, hu⟩
  rw [← encode_unary] at h2
  -- stage 3, `k` in unary
  obtain ⟨tk, htk, hk⟩ := Repeat.dimProg_runs_encode lam tau n 1
  rw [mul_one] at hk
  have h3 := RunsLe.withCtx dimProg_wellScoped
    (encode (((((sp, lp, lam, tau) : LenPar), n, d) : LenIn), unary s))
    (p := dimProg) (b := encode ((1 : ℕ), lam, n, tau)) ⟨tk, htk, hk⟩
  obtain ⟨tu', htu', hu'⟩ := toUnaryProg_runs (Repetition.reps lam tau n)
  have h4 := RunsLe.withCtx toUnaryProg_wellScoped
    (encode (((((sp, lp, lam, tau) : LenPar), n, d) : LenIn), unary s)) ⟨tu', htu', hu'⟩
  rw [← encode_unary] at h4
  -- stage 4, the calls to `L̄`
  have h5 := RunsLe.withCtx (mapCall_wellScoped hU) (encode (readK d, unary (Repetition.reps lam tau n)))
    (RunsLe.mapCall hU (encode lp) (lenQs n d s (Repetition.reps lam tau n)) f T Z hf hZ)
  have hA := RunsLe.pure lenA (((sp, lp, lam, tau) : LenPar), n, d)
  have hB := RunsLe.pure lenB ((((sp, lp, lam, tau) : LenPar), n, d), [(encode s : Data)])
  have hC := RunsLe.pure lenC ((((sp, lp, lam, tau) : LenPar), n, d), unary s)
  have hD := RunsLe.pure lenD (((((sp, lp, lam, tau) : LenPar), n, d), unary s),
    unary (Repetition.reps lam tau n))
  have hE := RunsLe.pure lenE ((readK d, unary (Repetition.reps lam tau n)),
    (lenQs n d s (Repetition.reps lam tau n)).map f)
  simp only [lenA_apply, lenB_apply, lenC_apply, lenD_apply, lenE_apply, encode_prod,
    encode_list_data, Detyping.Program.readNat_encode, List.headD_cons, length_unary] at hA hB hC hD hE
  simp only [encode_prod, encode_list_data, List.map_cons, List.map_nil] at h1 h2 h3 h4 h5
  have wE := lenE.closed
  have w9 := withCtx_wellScoped (mapCall_wellScoped hU)
  have w8 := seq_wellScoped w9 wE
  have w7 := seq_wellScoped lenD.closed w8
  have w6 := seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped) w7
  have w5 := seq_wellScoped (withCtx_wellScoped dimProg_wellScoped) w6
  have w4 := seq_wellScoped lenC.closed w5
  have w3 := seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped) w4
  have w2 := seq_wellScoped lenB.closed w3
  have w1 := seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU)) w2
  have c9 := RunsLe.seq wE h5 hE
  have c8 := RunsLe.seq w8 hD c9
  have c7 := RunsLe.seq w7 h4 c8
  have c6 := RunsLe.seq w6 h3 c7
  have c5 := RunsLe.seq w5 hC c6
  have c4 := RunsLe.seq w4 h2 c5
  have c3 := RunsLe.seq w3 hB c4
  have c2 := RunsLe.seq w2 h1 c3
  have c1 := RunsLe.seq w1 hA c2
  simp only [encode_prod, encode_list_data]
  refine c1.mono ?_
  unfold lenCoreCost
  simp only [List.length_singleton, encode_prod, encode_list_data, List.map_cons, List.map_nil,
    toUnaryCost]
  omega

/-- **Inversion of the core**: when the dimension query is answered by `s`, a halting run ran
`L̄` on every query, and output the concatenation of the results at the kind `κ`. -/
theorem lenCore_inv {univ : Prog} (hU : univ.WellScoped 1) (sp lp : Prog) (lam tau n : ℕ)
    (d : Data) (s : ℕ) {td : ℕ}
    (hdim : univ.Runs (.cons (encode sp) (encode (n, CL.Sampler.Query.dimension))) (encode s) td)
    {r : Data} {t : ℕ}
    (h : (lenCore univ).Runs (encode (((sp, lp, lam, tau) : LenPar), n, d)) r t) :
    ∃ rs : List Data, List.Forall₂ (fun q r => ∃ t', univ.Runs (.cons (encode lp) q) r t')
        (lenQs n d s (Repetition.reps lam tau n)) rs ∧
      r = encode (lenOut (readK d) (Repetition.reps lam tau n) rs) := by
  have wE := lenE.closed
  have w9 := withCtx_wellScoped (mapCall_wellScoped hU)
  have w8 := seq_wellScoped w9 wE
  have w7 := seq_wellScoped lenD.closed w8
  have w6 := seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped) w7
  have w5 := seq_wellScoped (withCtx_wellScoped dimProg_wellScoped) w6
  have w4 := seq_wellScoped lenC.closed w5
  have w3 := seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped) w4
  have w2 := seq_wellScoped lenB.closed w3
  have w1 := seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU)) w2
  -- the dimension query
  obtain ⟨t₁, h⟩ := seq_pure_inv lenA w1 _ h
  simp only [lenA_apply, encode_prod, encode_list_data] at h
  obtain ⟨v, s₀, t₂, e₀, hm, h⟩ := seq_inv w2 h
  obtain ⟨r₁, tm, -, hm₁, rfl⟩ := withCtx_inv (mapCall_wellScoped hU) hm
  obtain ⟨rs₁, hrs₁, rfl⟩ := mapCall_inv hU _ _ hm₁
  obtain ⟨r₀, ⟨td', hd⟩, hnil⟩ : ∃ r₀, (∃ t', univ.Runs (.cons (encode sp)
      (encode (n, CL.Sampler.Query.dimension))) r₀ t') ∧ rs₁ = [r₀] := by
    rcases hrs₁ with _ | ⟨h₀, hrest⟩
    cases hrest
    exact ⟨_, h₀, rfl⟩
  subst hnil
  obtain ⟨rfl, -⟩ := Eval.deterministic hd hdim
  -- the dimension in unary
  obtain ⟨t₃, h⟩ := seq_pure_inv lenB w3 ((((sp, lp, lam, tau) : LenPar), n, d),
    [(encode s : Data)]) h
  simp only [lenB_apply, Detyping.Program.readNat_encode, List.headD_cons, encode_prod] at h
  obtain ⟨tu, -, hu⟩ := toUnaryProg_runs s
  obtain ⟨t₄, h⟩ := seq_det_inv w4 (withCtx_runs toUnaryProg_wellScoped
    (encode ((((sp, lp, lam, tau) : LenPar), n, d) : LenIn)) hu) h
  -- `k` in unary
  obtain ⟨t₅, h⟩ := seq_pure_inv lenC w5 ((((sp, lp, lam, tau) : LenPar), n, d), unary s)
    (by rw [← encode_unary] at h; exact h)
  simp only [lenC_apply, encode_prod] at h
  obtain ⟨tk, -, hk⟩ := Repeat.dimProg_runs_encode lam tau n 1
  rw [mul_one] at hk
  obtain ⟨t₆, h⟩ := seq_det_inv w6 (withCtx_runs dimProg_wellScoped
    (encode (((((sp, lp, lam, tau) : LenPar), n, d) : LenIn), unary s))
    (b := encode ((1 : ℕ), lam, n, tau)) hk) (by simpa only [encode_prod] using h)
  obtain ⟨tu', -, hu'⟩ := toUnaryProg_runs (Repetition.reps lam tau n)
  obtain ⟨t₇, h⟩ := seq_det_inv w7 (withCtx_runs toUnaryProg_wellScoped
    (encode (((((sp, lp, lam, tau) : LenPar), n, d) : LenIn), unary s)) hu') h
  -- the calls to `L̄`
  obtain ⟨t₈, h⟩ := seq_pure_inv lenD w8 (((((sp, lp, lam, tau) : LenPar), n, d), unary s),
    unary (Repetition.reps lam tau n))
    (by rw [← encode_unary] at h; exact h)
  simp only [lenD_apply, encode_prod, encode_list_data, length_unary] at h
  obtain ⟨v, s₉, t₉, e₉, hm, h⟩ := seq_inv wE h
  obtain ⟨r₂, tm₂, -, hm₂, rfl⟩ := withCtx_inv (mapCall_wellScoped hU) hm
  obtain ⟨rs, hrs, rfl⟩ := mapCall_inv hU _ _ hm₂
  refine ⟨rs, hrs, ?_⟩
  obtain ⟨tE, -, hE⟩ := lenE.computes ((readK d, unary (Repetition.reps lam tau n)), rs)
  have := (Eval.deterministic h hE).1
  simpa using this

/-! ## The calculator -/

/-- The program of the repeated answer-length calculator: the core with `(S̄, L̄, λ, τ)` stored. -/
noncomputable def repLenProg (sp lp : Prog) (lam tau : ℕ) : Prog :=
  hardcode (lenCore selfUniversal.univ) (encode ((sp, lp, lam, tau) : LenPar))

/-- **The repeated answer-length calculator.** -/
noncomputable def repLen {ℓ : ℕ} (S : CL.Sampler ℓ) (L : Decider) (lam tau : ℕ) : Decider :=
  ⟨repLenProg S.prog L.prog lam tau,
    hardcode_wellScoped (lenCore_wellScoped selfUniversal.closed) _⟩

theorem readQ_encode (x : BitStr) (κ : Bool) : readQ (encode (x, κ)) = x := by
  simp [readQ, encode_prod, Detyping.Program.readBits_encode]

theorem readK_encode (x : BitStr) (κ : Bool) : readK (encode (x, κ)) = κ := by
  simp only [readK, encode_prod, treeTail_cons]
  cases κ <;> rfl

/-- The `i`-th block of a question of `𝔽₂^{k s}` is the `i`-th chunk of its bit string. -/
theorem toBits_blockEquiv {k s : ℕ} (x : Fin (k * s) → 𝔽₂) (i : Fin k) :
    toBits (blockEquiv finProdFinEquiv x i) = Cost.Data.chunk s i (toBits x) := by
  have h := block_ofBits (k := k) (s := s) (toBits x) i
  rw [ofBits_toBits] at h
  change toBits (block finProdFinEquiv i x) = _
  rw [h, toBits_ofBits (length_chunk (by simp) i)]

theorem blocks_toBits {k s : ℕ} (x : Fin (k * s) → 𝔽₂) :
    blocks (toBits x) s k = List.ofFn fun i => toBits (blockEquiv finProdFinEquiv x i) := by
  simp only [blocks, toBits_blockEquiv]

theorem exists_of_forall₂ {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, R a b
  | _, _, .nil, _, h => by simp at h
  | a' :: _, b' :: _, .cons hab hrest, a, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨b', hab⟩
    · exact exists_of_forall₂ hrest a h

/-- The output at the queries of a list of blocks: the concatenation of the results at the
kind `κ`. -/
theorem lenOut_lenQueries (n : ℕ) (bl : List BitStr) (κ : Bool) (f : Data → Data) {k : ℕ}
    (hk : bl.length = k) :
    lenOut κ k ((lenQueries n bl).map f) =
      (bl.map fun xi => Detyping.Program.rawList (f (encode (n, xi, κ)))).flatten := by
  subst hk
  unfold lenOut lenQueries
  rw [List.map_append]
  cases κ
  · rw [if_neg (by decide), List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    simp [List.map_map, Function.comp_def]
  · rw [if_pos rfl, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp)]
    simp [List.map_map, Function.comp_def]

/-- The length of a list concatenated over the coordinates. -/
theorem length_flatten_map_ofFn {α : Type*} {k : ℕ} (g : Fin k → BitStr) (F : BitStr → List α) :
    ((List.ofFn g).map F).flatten.length = ∑ i, (F (g i)).length := by
  rw [List.length_flatten, List.map_map, List.map_ofFn, List.sum_ofFn]
  rfl

section Spec

variable {ℓ : ℕ} (V : TailoredVerifier ℓ) (lam tau : ℕ)

open TailoredVerifier

/-- The queries at a question of the repeated verifier are those of its coordinates. -/
theorem lenQs_toBits (n : ℕ) (x : Fin (K lam tau n * V.sampler.dim n) → 𝔽₂) (κ : Bool) :
    lenQs n (encode (toBits x, κ)) (V.sampler.dim n) (K lam tau n) =
      lenQueries n (List.ofFn fun i => toBits (qc V lam tau n x i)) := by
  rw [lenQs, readQ_encode, blocks_toBits]

/-- The dimension query, through the universal machine. -/
theorem dim_univ (n : ℕ) : ∃ td, selfUniversal.univ.Runs
    (.cons (encode V.sampler.prog) (encode (n, CL.Sampler.Query.dimension)))
      (encode (V.sampler.dim n)) td := by
  obtain ⟨t, h⟩ := V.sampler.runs_dimension n
  obtain ⟨t', -, h'⟩ := selfUniversal.time_le _ _ _ _ h
  exact ⟨t', h'⟩

/-- The run of the calculator from a run of its core. -/
theorem repLen_runs_of {n : ℕ} {d r : Data} {t : ℕ}
    (h : (lenCore selfUniversal.univ).Runs
      (encode (((V.sampler.prog, V.len.prog, lam, tau) : LenPar), n, d)) r t) :
    ∃ t', (repLen V.sampler V.len lam tau).prog.Runs (.cons (encode n) d) r t' :=
  ⟨_, hardcode_time (lenCore_wellScoped selfUniversal.closed) h⟩

/-- **`RepSpec.len_eq`**: at a question all of whose coordinates have their lengths, the
calculator outputs the sum of the coordinates' lengths. -/
theorem repLen_lenIs (n : ℕ) (x : Fin (K lam tau n * V.sampler.dim n) → 𝔽₂)
    (hx : ∀ i, V.LenDefined n (toBits (qc V lam tau n x i))) (κ : Bool) :
    LenIs (repLen V.sampler V.len lam tau) n (toBits x) κ
      (∑ i, V.lenOf n (toBits (qc V lam tau n x i)) κ) := by
  classical
  set qs := lenQs n (encode (toBits x, κ)) (V.sampler.dim n) (K lam tau n) with hqs
  let f : Data → Data := fun q =>
    if h : ∃ r t, selfUniversal.univ.Runs (.cons (encode V.len.prog) q) r t then h.choose else .nil
  have hf : ∀ i (b : Bool), ∃ t, V.len.prog.Runs (encode (n, toBits (qc V lam tau n x i), b))
      (f (encode (n, toBits (qc V lam tau n x i), b))) t := by
    intro i b
    obtain ⟨k, t, dd, hrun, -⟩ := hx i b
    obtain ⟨t', -, hu⟩ := selfUniversal.time_le _ _ _ _ hrun
    have hex : ∃ r t, selfUniversal.univ.Runs
        (.cons (encode V.len.prog) (encode (n, toBits (qc V lam tau n x i), b))) r t := ⟨_, _, hu⟩
    obtain ⟨t'', h''⟩ := selfUniversal.halts_of _ _ _ _ hex.choose_spec.choose_spec
    refine ⟨t'', ?_⟩
    simpa only [f, dif_pos hex] using h''
  have hmem : ∀ q ∈ qs, ∃ t, selfUniversal.univ.Runs (.cons (encode V.len.prog) q) (f q) t := by
    intro q hq
    rw [hqs, lenQs_toBits, lenQueries, List.mem_append, List.mem_map, List.mem_map] at hq
    rcases hq with ⟨xi, hxi, rfl⟩ | ⟨xi, hxi, rfl⟩ <;>
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hxi
      obtain ⟨t, h⟩ := hf i _
      obtain ⟨t', -, hu⟩ := selfUniversal.time_le _ _ _ _ h
      exact ⟨t', hu⟩
  obtain ⟨T, hT⟩ := Repeat.exists_uniform_bound qs
    (fun q t => selfUniversal.univ.Runs (.cons (encode V.len.prog) q) (f q) t) hmem
  obtain ⟨td, hd⟩ := dim_univ V n
  obtain ⟨t₀, -, h₀⟩ := lenCore_runsLe selfUniversal.closed V.sampler.prog V.len.prog lam tau n
    (encode (toBits x, κ)) (V.sampler.dim n) ⟨td, le_rfl, hd⟩ f T _ hT le_rfl
  obtain ⟨t₁, h₁⟩ := repLen_runs_of V lam tau h₀
  refine ⟨t₁, _, h₁, ?_⟩
  rw [encode_list_data, list, spineList_ofList, List.length_map, readK_encode, ← hqs, hqs,
    lenQs_toBits]
  rw [lenOut_lenQueries n _ κ f (by simp), length_flatten_map_ofFn]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [rawList_eq_spineList]
  obtain ⟨t, h⟩ := hf i κ
  exact LenIs.unique ⟨t, _, h, rfl⟩ (Classical.choose_spec (hx i κ) |> fun h' => by
    unfold lenOf; rw [dif_pos (hx i κ)]; exact h')

/-- **`RepSpec.good_of_len`**: the calculator halts only at questions all of whose coordinates
have their lengths. -/
theorem good_of_repLen (n : ℕ) (x : Fin (K lam tau n * V.sampler.dim n) → 𝔽₂) (κ : Bool) (m : ℕ)
    (h : LenIs (repLen V.sampler V.len lam tau) n (toBits x) κ m) (i : Fin (K lam tau n)) :
    V.LenDefined n (toBits (qc V lam tau n x i)) := by
  obtain ⟨t, r, hr, -⟩ := h
  obtain ⟨t', -, hc⟩ := hardcode_time_rev (lenCore_wellScoped selfUniversal.closed) hr
  obtain ⟨td, hd⟩ := dim_univ V n
  obtain ⟨rs, hrs, -⟩ := lenCore_inv selfUniversal.closed V.sampler.prog V.len.prog lam tau n
    (encode (toBits x, κ)) (V.sampler.dim n) hd (r := r) (t := t') hc
  intro b
  have hq : encode (n, toBits (qc V lam tau n x i), b) ∈
      lenQs n (encode (toBits x, κ)) (V.sampler.dim n) (K lam tau n) := by
    rw [lenQs_toBits, lenQueries, List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, rfl⟩)
    · exact Or.inr (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨i, rfl⟩, rfl⟩)
  obtain ⟨r', t'', hu⟩ := exists_of_forall₂ hrs _ hq
  obtain ⟨t₃, h₃⟩ := selfUniversal.halts_of _ _ _ _ hu
  exact ⟨_, t₃, r', h₃, rfl⟩

end Spec

/-- **The lengths of the repeated calculator** are at most `k(n)` times the input's. -/
theorem repLen_lenBound {ℓ : ℕ} (S : CL.Sampler ℓ) (L : Decider) (lam tau n B : ℕ)
    (hB : LenBound L n B) :
    LenBound (repLen S L lam tau) n (Repetition.reps lam tau n * B) := by
  rintro x κ m ⟨t, r, hr, rfl⟩
  obtain ⟨t', -, hc⟩ := hardcode_time_rev (lenCore_wellScoped selfUniversal.closed) hr
  obtain ⟨td, hd⟩ : ∃ td, selfUniversal.univ.Runs
      (.cons (encode S.prog) (encode (n, CL.Sampler.Query.dimension))) (encode (S.dim n)) td := by
    obtain ⟨t, h⟩ := S.runs_dimension n
    obtain ⟨t', -, h'⟩ := selfUniversal.time_le _ _ _ _ h
    exact ⟨t', h'⟩
  obtain ⟨rs, hrs, rfl⟩ := lenCore_inv selfUniversal.closed S.prog L.prog lam tau n
    (encode (x, κ)) (S.dim n) hd (r := r) (t := t') hc
  have hlen : rs.length = 2 * Repetition.reps lam tau n := by
    rw [← hrs.length_eq]; simp [lenQs, lenQueries]; omega
  -- every result is a length of `L`
  have hres : ∀ r ∈ rs, (spineList r).length ≤ B := by
    intro r hr
    obtain ⟨-, hall⟩ := List.forall₂_iff_get.1 hrs
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
    obtain ⟨t₁, hu⟩ := hall i (by rw [hrs.length_eq]; exact hi) hi
    obtain ⟨t₂, h₂⟩ := selfUniversal.halts_of _ _ _ _ hu
    have hq := List.getElem_mem (l := lenQs n (encode (x, κ)) (S.dim n) (Repetition.reps lam tau n))
      (by rw [hrs.length_eq]; exact hi)
    unfold lenQs lenQueries at hq
    rw [List.mem_append, List.mem_map, List.mem_map] at hq
    rcases hq with ⟨xi, -, hq⟩ | ⟨xi, -, hq⟩ <;>
    · simp only [List.get_eq_getElem] at h₂
      exact hB _ _ _ ⟨t₂, _, (by rw [hq]; exact h₂), rfl⟩
  rw [encode_list_data, list, spineList_ofList, List.map_id, lenOut, List.length_flatten,
    List.map_map]
  have hsel : ∀ l ⊆ rs, ((l.map ((List.length) ∘ Detyping.Program.rawList)).sum ≤ l.length * B) := by
    intro l hl
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
      have ha := hres a (hl (by simp))
      rw [rawList_eq_spineList]
      have := ih (fun b hb => hl (by simp [hb]))
      nlinarith
  split_ifs
  · refine (hsel _ (List.drop_subset _ _)).trans ?_
    rw [List.length_drop, hlen]
    exact Nat.mul_le_mul_right _ (by omega)
  · refine (hsel _ (List.take_subset _ _)).trans ?_
    rw [List.length_take]
    exact Nat.mul_le_mul_right _ (min_le_left _ _)

end MIPRE.Tailored.RepProg

end

/- MIPRE.Tailored.Repeat.LpProg -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The repeated linear-constraints processor

The linear-constraints processor of the repeated tailored verifier (issue #280, P2b), on
`(n, x, y, a^R, b^R)`, with the input sampler `S̄`, calculator `L̄` and processor `P̄` and the
parameters `(λ, τ)` stored:

1. the dimension `s` and `k = k(n)` in unary, as the calculator does;
2. cut `x` and `y` into their `k` blocks, and run `L̄` on both kinds of every block of both;
3. from the lengths, cut `a^R` and `b^R` into the coordinates' readable answers, and run `P̄`
   on `(n, xᵢ, yᵢ, a^R_i, b^R_i)` for every coordinate;
4. output every coordinate's constraints, padded to all the variables (`padWithL`, which is
   `TailoredGame.padCons`).
-/

namespace MIPRE.Tailored.RepProg

open Cost Cost.Data Cost.Prog Cost.PolyTimeFun CL Calls Polynomial

/-! ## The stages -/

/-- The stored data of the processor: `(S̄, L̄, P̄, λ, τ)`. -/
abbrev LpPar : Type := Prog × Prog × Prog × ℕ × ℕ

/-- The input of the core: the stored data and `(n, d)`. -/
abbrev LpIn : Type := LpPar × ℕ × Data

/-- Stage 1: the call to `S̄` on the dimension query. -/
noncomputable def lpA : PolyTimeFun LpIn (LpIn × (Prog × List Data)) :=
  (PolyTimeFun.id _).pair ((fst.comp fst).pair (listOf [dimQueryF (fst.comp snd)]))

@[simp] theorem lpA_apply (a : LpIn) :
    lpA a = (a, (a.1.1, [encode (a.2.1, CL.Sampler.Query.dimension)])) := rfl

/-- Stage 2: read the dimension. -/
noncomputable def lpB : PolyTimeFun (LpIn × List Data) (LpIn × ℕ) :=
  fst.pair (Detyping.Program.readNat.comp ((headD Data.nil).comp snd))

@[simp] theorem lpB_apply (p : LpIn × List Data) :
    lpB p = (p.1, Detyping.Program.readNat (p.2.headD .nil)) := rfl

/-- Stage 3: the input of `dimProg` computing `k`. -/
noncomputable def lpC : PolyTimeFun (LpIn × Unary) ((LpIn × Unary) × (ℕ × ℕ × ℕ × ℕ)) :=
  (PolyTimeFun.id _).pair ((const 1).pair
    ((fst.comp (snd.comp (snd.comp (snd.comp fst)))).comp fst |>.pair
    ((fst.comp (snd.comp fst)).pair ((snd.comp (snd.comp (snd.comp (snd.comp fst)))).comp fst))))

@[simp] theorem lpC_apply (a : LpIn) (us : Unary) :
    lpC (a, us) = ((a, us), (1, a.1.2.2.2.1, a.2.1, a.1.2.2.2.2)) := rfl

/-- The four components of the datum `d = (x, y, a^R, b^R)`. -/
noncomputable def readX (d : Data) : BitStr := Detyping.Program.readBits (treeHead d)

noncomputable def readY (d : Data) : BitStr := Detyping.Program.readBits (treeHead (treeTail d))

noncomputable def readAR (d : Data) : BitStr :=
  Detyping.Program.readBits (treeHead (treeTail (treeTail d)))

noncomputable def readBR (d : Data) : BitStr :=
  Detyping.Program.readBits (treeTail (treeTail (treeTail d)))

theorem read_encode (x y aR bR : BitStr) :
    readX (encode (x, y, aR, bR)) = x ∧ readY (encode (x, y, aR, bR)) = y ∧
      readAR (encode (x, y, aR, bR)) = aR ∧ readBR (encode (x, y, aR, bR)) = bR := by
  simp [readX, readY, readAR, readBR, encode_prod, Detyping.Program.readBits_encode]

noncomputable def readXF : PolyTimeFun Data BitStr :=
  Detyping.Program.readBits.comp treeHead

noncomputable def readYF : PolyTimeFun Data BitStr :=
  Detyping.Program.readBits.comp (treeHead.comp treeTail)

noncomputable def readARF : PolyTimeFun Data BitStr :=
  Detyping.Program.readBits.comp (treeHead.comp (treeTail.comp treeTail))

noncomputable def readBRF : PolyTimeFun Data BitStr :=
  Detyping.Program.readBits.comp (treeTail.comp (treeTail.comp treeTail))

/-- The state after `k` in unary: `((a, s), k)`. -/
abbrev LpSt : Type := (LpIn × Unary) × Unary

/-- The blocks of `x` and of `y` at a state. -/
noncomputable def blocksX (st : LpSt) : List BitStr :=
  blocks (readX st.1.1.2.2) st.1.2.length st.2.length

noncomputable def blocksY (st : LpSt) : List BitStr :=
  blocks (readY st.1.1.2.2) st.1.2.length st.2.length

noncomputable def blocksXF : PolyTimeFun LpSt (List BitStr) :=
  congr (blocksF.comp (((readXF.comp (snd.comp (snd.comp (fst.comp fst)))).pair (snd.comp fst)).pair
    snd)) blocksX (by intro st; simp [blocksX, readX, readXF])

@[simp] theorem blocksXF_apply (st : LpSt) : blocksXF st = blocksX st := congr_apply _ _ _ _

noncomputable def blocksYF : PolyTimeFun LpSt (List BitStr) :=
  congr (blocksF.comp (((readYF.comp (snd.comp (snd.comp (fst.comp fst)))).pair (snd.comp fst)).pair
    snd)) blocksY (by intro st; simp [blocksY, readY, readYF])

@[simp] theorem blocksYF_apply (st : LpSt) : blocksYF st = blocksY st := congr_apply _ _ _ _

/-- The length queries: every block of `x` at both kinds, then every block of `y`. -/
noncomputable def lpLenQs (st : LpSt) : List Data :=
  lenQueries st.1.1.2.1 (blocksX st) ++ lenQueries st.1.1.2.1 (blocksY st)

/-- The length queries at a list of blocks, in polynomial time. -/
noncomputable def lenQueriesF : PolyTimeFun (List BitStr × ℕ) (List Data) :=
  congr (append.comp ((mapWith (lenQueryF false)).pair (mapWith (lenQueryF true))))
    (fun p => lenQueries p.2 p.1) (by rintro ⟨bl, n⟩; simp [lenQueries])

@[simp] theorem lenQueriesF_apply (p : List BitStr × ℕ) : lenQueriesF p = lenQueries p.2 p.1 :=
  congr_apply _ _ _ _

/-- Stage 4: the queries to `L̄`. -/
noncomputable def lpD : PolyTimeFun LpSt (LpSt × (Prog × List Data)) :=
  congr ((PolyTimeFun.id _).pair ((fst.comp (snd.comp (fst.comp (fst.comp fst)))).pair
    (append.comp ((lenQueriesF.comp (blocksXF.pair (fst.comp (snd.comp (fst.comp fst))))).pair
      (lenQueriesF.comp (blocksYF.pair (fst.comp (snd.comp (fst.comp fst)))))))))
    (fun st => (st, (st.1.1.1.2.1, lpLenQs st))) (by intro st; simp [lpLenQs])

@[simp] theorem lpD_apply (st : LpSt) : lpD st = (st, (st.1.1.1.2.1, lpLenQs st)) :=
  congr_apply _ _ _ _

/-! ## From the lengths to the queries to the processor -/

/-- The lengths, in unary, of a list of outputs of the calculator. -/
def lensOf (rs : List Data) : List Unary :=
  rs.map fun r => unary (Detyping.Program.rawList r).length

noncomputable def lensOfF : PolyTimeFun (List Data) (List Unary) :=
  congr (map (length.comp (ofEncodeEq Detyping.Program.rawList Detyping.Program.encode_rawList)))
    lensOf (by intro rs; simp [lensOf])

/-- The `j`-th quarter of the results, `k` each. -/
def quarter (rs : List Data) (k j : ℕ) : List Data := (rs.drop (j * k)).take k

/-- The twelve lengths of every coordinate, from the results of the calls to `L̄`. -/
def lpPads (rs : List Data) (k : ℕ) : List (List Unary) :=
  padData (lensOf (quarter rs k 0)) (lensOf (quarter rs k 1)) (lensOf (quarter rs k 2))
    (lensOf (quarter rs k 3))

/-- The query to `P̄` at a coordinate: its blocks and its readable answers. -/
def lpQuery (n : ℕ) (aR bR : BitStr) (q : (BitStr × BitStr) × List Unary) : Data :=
  encode (n, q.1.1, q.1.2, (aR.drop (q.2.getD 0 []).length).take (q.2.getD 1 []).length,
    (bR.drop (q.2.getD 6 []).length).take (q.2.getD 7 []).length)

/-- The queries to `P̄`. -/
def lpQueries (n : ℕ) (bx by' : List BitStr) (aR bR : BitStr) (pads : List (List Unary)) :
    List Data :=
  ((bx.zip by').zip pads).map (lpQuery n aR bR)

/-- `j` blocks of `k` dropped. -/
noncomputable def dropTimesF : ℕ → PolyTimeFun (List Data × Unary) (List Data)
  | 0 => fst
  | j + 1 => drop.comp ((dropTimesF j).pair snd)

theorem dropTimesF_apply (rs : List Data) (uk : Unary) :
    ∀ j, dropTimesF j (rs, uk) = rs.drop (j * uk.length)
  | 0 => by simp [dropTimesF]
  | j + 1 => by
    simp only [dropTimesF, comp_apply, pair_apply, snd_apply, drop_apply, dropTimesF_apply rs uk j,
      List.drop_drop]
    congr 1
    ring

noncomputable def quarterF (j : ℕ) : PolyTimeFun (List Data × Unary) (List Data) :=
  congr (take.comp ((dropTimesF j).pair snd)) (fun p => quarter p.1 p.2.length j) (by
    rintro ⟨rs, uk⟩; simp [quarter, dropTimesF_apply])

@[simp] theorem quarterF_apply (j : ℕ) (p : List Data × Unary) :
    quarterF j p = quarter p.1 p.2.length j := congr_apply _ _ _ _

/-- The concatenation of the four triples of a coordinate. -/
noncomputable def concat4F :
    PolyTimeFun ((List Unary × List Unary) × (List Unary × List Unary)) (List Unary) :=
  append.comp ((append.comp ((fst.comp fst).pair (snd.comp fst))).pair
    (append.comp ((fst.comp snd).pair (snd.comp snd))))

noncomputable def lpPadsF : PolyTimeFun (List Data × Unary) (List (List Unary)) :=
  congr ((map concat4F).comp (zip.comp
    ((zip.comp ((triplesF.comp (lensOfF.comp (quarterF 0))).pair
      (triplesF.comp (lensOfF.comp (quarterF 1))))).pair
    (zip.comp ((triplesF.comp (lensOfF.comp (quarterF 2))).pair
      (triplesF.comp (lensOfF.comp (quarterF 3))))))))
    (fun p => lpPads p.1 p.2.length) (fun _ => rfl)

@[simp] theorem lpPadsF_apply (p : List Data × Unary) : lpPadsF p = lpPads p.1 p.2.length :=
  congr_apply _ _ _ _

/-- The query to `P̄` at a coordinate, in polynomial time. -/
noncomputable def lpQueryF :
    PolyTimeFun (((BitStr × BitStr) × List Unary) × (ℕ × BitStr × BitStr)) Data :=
  congr (Detyping.Program.encoded.comp ((fst.comp snd).pair ((fst.comp (fst.comp fst)).pair
    ((snd.comp (fst.comp fst)).pair
      ((take.comp ((drop.comp ((fst.comp (snd.comp snd)).pair ((nthD [] 0).comp (snd.comp fst)))).pair
        ((nthD [] 1).comp (snd.comp fst)))).pair
      (take.comp ((drop.comp ((snd.comp (snd.comp snd)).pair ((nthD [] 6).comp (snd.comp fst)))).pair
        ((nthD [] 7).comp (snd.comp fst)))))))))
    (fun p => lpQuery p.2.1 p.2.2.1 p.2.2.2 p.1) (by
      rintro ⟨q, n, aR, bR⟩; simp [lpQuery])

/-- The queries to `P̄`, in polynomial time. -/
noncomputable def lpQueriesF :
    PolyTimeFun (((List BitStr × List BitStr) × List (List Unary)) × (ℕ × BitStr × BitStr))
      (List Data) :=
  congr ((mapWith lpQueryF).comp ((zip.comp ((zip.comp (fst.comp fst)).pair (snd.comp fst))).pair
    snd))
    (fun p => lpQueries p.2.1 p.1.1.1 p.1.1.2 p.2.2.1 p.2.2.2 p.1.2) (by
      rintro ⟨⟨⟨bx, by'⟩, pads⟩, n, aR, bR⟩
      simp [lpQueries, lpQueryF])

@[simp] theorem lpQueriesF_apply
    (p : ((List BitStr × List BitStr) × List (List Unary)) × (ℕ × BitStr × BitStr)) :
    lpQueriesF p = lpQueries p.2.1 p.1.1.1 p.1.1.2 p.2.2.1 p.2.2.2 p.1.2 := congr_apply _ _ _ _

/-- The queries to `P̄` at a state and the results of the calls to `L̄`. -/
noncomputable def lpPQs (st : LpSt) (rs : List Data) : List Data :=
  lpQueries st.1.1.2.1 (blocksX st) (blocksY st) (readAR st.1.1.2.2) (readBR st.1.1.2.2)
    (lpPads rs st.2.length)

/-- Projections of `(st, rs)`. -/
noncomputable def ppF : PolyTimeFun (LpSt × List Data) Prog :=
  fst.comp (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))

noncomputable def nF : PolyTimeFun (LpSt × List Data) ℕ :=
  fst.comp (snd.comp (fst.comp (fst.comp fst)))

noncomputable def dF : PolyTimeFun (LpSt × List Data) Data :=
  snd.comp (snd.comp (fst.comp (fst.comp fst)))

noncomputable def padsF : PolyTimeFun (LpSt × List Data) (List (List Unary)) :=
  lpPadsF.comp (snd.pair (snd.comp fst))

/-- Stage 5: the queries to `P̄`; the context is the twelve lengths of every coordinate. -/
noncomputable def lpE : PolyTimeFun (LpSt × List Data) (List (List Unary) × (Prog × List Data)) :=
  congr (padsF.pair (ppF.pair (lpQueriesF.comp
      ((((blocksXF.comp fst).pair (blocksYF.comp fst)).pair padsF).pair
        (nF.pair ((readARF.comp dF).pair (readBRF.comp dF)))))))
    (fun p => (lpPads p.2 p.1.2.length, (p.1.1.1.1.2.2.1, lpPQs p.1 p.2))) (by
      rintro ⟨st, rs⟩
      simp [lpPQs, readAR, readBR, readARF, readBRF, ppF, nF, dF, padsF])

@[simp] theorem lpE_apply (p : LpSt × List Data) :
    lpE p = (lpPads p.2 p.1.2.length, (p.1.1.1.1.2.2.1, lpPQs p.1 p.2)) := congr_apply _ _ _ _

theorem readBits_eq_bitsD (d : Data) : Detyping.Program.readBits d = bitsD d := by
  change (Detyping.Program.rawList d).map Detyping.Program.rawTruth = (spineList d).map bitD
  rw [rawList_eq_spineList]
  congr 1

/-- The output: every coordinate's constraints, padded. -/
def lpOut (pads : List (List Unary)) (rs : List Data) : List BitStr :=
  ((pads.zip rs).map fun q => (bitsListD q.2).map (padWithL q.1)).flatten

/-- `bitsListD`, in polynomial time. -/
noncomputable def bitsListDF : PolyTimeFun Data (List BitStr) :=
  congr ((map Detyping.Program.readBits).comp
      (ofEncodeEq Detyping.Program.rawList Detyping.Program.encode_rawList))
    bitsListD (by
      intro d
      simp only [comp_apply, map_apply, ofEncodeEq_apply, bitsListD, rawList_eq_spineList]
      exact List.map_congr_left fun d _ => readBits_eq_bitsD d)

@[simp] theorem bitsListDF_apply (d : Data) : bitsListDF d = bitsListD d := congr_apply _ _ _ _

/-- Stage 6: the output. -/
noncomputable def lpF : PolyTimeFun (List (List Unary) × List Data) (List BitStr) :=
  congr (flattenF.comp ((map ((mapWith padWithF).comp ((bitsListDF.comp snd).pair fst))).comp zip))
    (fun p => lpOut p.1 p.2) (by
      rintro ⟨pads, rs⟩
      simp only [comp_apply, flattenF_apply, map_apply, zip_apply, lpOut]
      congr 1)

@[simp] theorem lpF_apply (p : List (List Unary) × List Data) : lpF p = lpOut p.1 p.2 :=
  congr_apply _ _ _ _

/-! ## The program -/

/-- **The core of the repeated linear-constraints processor**, on `((S̄, L̄, P̄, λ, τ), (n, d))`. -/
noncomputable def lpCore (univ : Prog) : Prog :=
  seq lpA.code (seq (withCtx (mapCall univ)) (seq lpB.code (seq (withCtx toUnaryProg)
    (seq lpC.code (seq (withCtx dimProg) (seq (withCtx toUnaryProg)
      (seq lpD.code (seq (withCtx (mapCall univ)) (seq lpE.code
        (seq (withCtx (mapCall univ)) lpF.code))))))))))

theorem lpCore_wellScoped {univ : Prog} (hU : univ.WellScoped 1) : (lpCore univ).WellScoped 1 :=
  seq_wellScoped lpA.closed (seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU))
    (seq_wellScoped lpB.closed (seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped)
      (seq_wellScoped lpC.closed (seq_wellScoped (withCtx_wellScoped dimProg_wellScoped)
        (seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped)
          (seq_wellScoped lpD.closed (seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU))
            (seq_wellScoped lpE.closed (seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU))
              lpF.closed))))))))))

/-! ## The run -/

/-- The state after the first stages: `((a, s), k)`. -/
abbrev lpSt (sp lp pp : Prog) (lam tau n : ℕ) (d : Data) (s : ℕ) : LpSt :=
  (((((sp, lp, pp, lam, tau) : LpPar), n, d), unary s), unary (Repetition.reps lam tau n))

/-- The cost of the core, stage by stage, with the dimension query of cost at most `Td`, the
calls to `L̄` of cost at most `T₁` with bound `Z₁` on the second loop, and the calls to `P̄` of
cost at most `T₂` with bound `Z₂` on the third. -/
noncomputable def lpCoreCost (sp lp pp : Prog) (lam tau n : ℕ) (d : Data) (s Td T₁ Z₁ T₂ Z₂ : ℕ)
    (rs₁ rs₂ : List Data) : ℕ :=
  let a : LpIn := ((sp, lp, pp, lam, tau), n, d)
  let qd : Data := encode (n, CL.Sampler.Query.dimension)
  let k := Repetition.reps lam tau n
  let st := lpSt sp lp pp lam tau n d s
  lpA.timeBound.eval (esize a) +
    ((encode a : Data).size + (Data.cons (encode sp) (list [qd])).size +
      mapCallCost 1 Td (encode sp : Data).size
        ((list [qd]).size + (list [(encode s : Data)]).size + 1) + 5) +
    lpB.timeBound.eval (esize (a, [(encode s : Data)])) +
    ((encode a : Data).size + (encode s : Data).size + toUnaryCost s + 5) +
    lpC.timeBound.eval (esize (a, unary s)) +
    ((encode (a, unary s) : Data).size + (encode ((1 : ℕ), lam, n, tau) : Data).size +
      (dimCost tau (Nat.size lam + Nat.size n) (esize lam) (esize n) (esize (1 : ℕ)) + 3) + 5) +
    ((encode (a, unary s) : Data).size + (encode k : Data).size + toUnaryCost k + 5) +
    lpD.timeBound.eval (esize st) +
    ((encode st : Data).size + (Data.cons (encode lp) (list (lpLenQs st))).size +
      mapCallCost (lpLenQs st).length T₁ (encode lp : Data).size Z₁ + 5) +
    lpE.timeBound.eval (esize (st, rs₁)) +
    ((encode (lpPads rs₁ k) : Data).size + (Data.cons (encode pp) (list (lpPQs st rs₁))).size +
      mapCallCost (lpPQs st rs₁).length T₂ (encode pp : Data).size Z₂ + 5) +
    lpF.timeBound.eval (esize (lpPads rs₁ k, rs₂)) + 11

/-- **The run of the core**, from runs of the calls: the dimension query answered by `s`, the
calls to `L̄` by `f₁` and the calls to `P̄` by `f₂`. -/
theorem lpCore_runsLe {univ : Prog} (hU : univ.WellScoped 1) (sp lp pp : Prog) (lam tau n : ℕ)
    (d : Data) (s : ℕ) {Td : ℕ}
    (hdim : RunsLe univ (.cons (encode sp) (encode (n, CL.Sampler.Query.dimension))) (encode s) Td)
    (f₁ f₂ : Data → Data) (T₁ Z₁ T₂ Z₂ : ℕ)
    (hf₁ : ∀ q ∈ lpLenQs (lpSt sp lp pp lam tau n d s), RunsLe univ (.cons (encode lp) q) (f₁ q) T₁)
    (hZ₁ : (list (lpLenQs (lpSt sp lp pp lam tau n d s))).size +
      (list ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁)).size + 1 ≤ Z₁)
    (hf₂ : ∀ q ∈ lpPQs (lpSt sp lp pp lam tau n d s) ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁),
      RunsLe univ (.cons (encode pp) q) (f₂ q) T₂)
    (hZ₂ : (list (lpPQs (lpSt sp lp pp lam tau n d s)
        ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁))).size +
      (list ((lpPQs (lpSt sp lp pp lam tau n d s)
        ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁)).map f₂)).size + 1 ≤ Z₂) :
    RunsLe (lpCore univ) (encode (((sp, lp, pp, lam, tau) : LpPar), n, d))
      (encode (lpOut (lpPads ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁)
          (Repetition.reps lam tau n))
        ((lpPQs (lpSt sp lp pp lam tau n d s)
          ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁)).map f₂)))
      (lpCoreCost sp lp pp lam tau n d s Td T₁ Z₁ T₂ Z₂
        ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁)
        ((lpPQs (lpSt sp lp pp lam tau n d s)
          ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁)).map f₂)) := by
  have h1 := RunsLe.withCtx (mapCall_wellScoped hU) (encode (((sp, lp, pp, lam, tau) : LpPar), n, d))
    (RunsLe.mapCall hU (encode sp) [encode (n, CL.Sampler.Query.dimension)] (fun _ => encode s) Td
      _ (by simpa using hdim) le_rfl)
  obtain ⟨tu, htu, hu⟩ := toUnaryProg_runs s
  have h2 := RunsLe.withCtx toUnaryProg_wellScoped (encode (((sp, lp, pp, lam, tau) : LpPar), n, d))
    ⟨tu, htu, hu⟩
  rw [← encode_unary] at h2
  obtain ⟨tk, htk, hk⟩ := Repeat.dimProg_runs_encode lam tau n 1
  rw [mul_one] at hk
  have h3 := RunsLe.withCtx dimProg_wellScoped
    (encode (((((sp, lp, pp, lam, tau) : LpPar), n, d) : LpIn), unary s))
    (p := dimProg) (b := encode ((1 : ℕ), lam, n, tau)) ⟨tk, htk, hk⟩
  obtain ⟨tu', htu', hu'⟩ := toUnaryProg_runs (Repetition.reps lam tau n)
  have h4 := RunsLe.withCtx toUnaryProg_wellScoped
    (encode (((((sp, lp, pp, lam, tau) : LpPar), n, d) : LpIn), unary s)) ⟨tu', htu', hu'⟩
  rw [← encode_unary] at h4
  have h5 := RunsLe.withCtx (mapCall_wellScoped hU) (encode (lpSt sp lp pp lam tau n d s))
    (RunsLe.mapCall hU (encode lp) _ f₁ T₁ Z₁ hf₁ hZ₁)
  have h6 := RunsLe.withCtx (mapCall_wellScoped hU)
    (encode (lpPads ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁) (Repetition.reps lam tau n)))
    (RunsLe.mapCall hU (encode pp) _ f₂ T₂ Z₂ hf₂ hZ₂)
  have hA := RunsLe.pure lpA (((sp, lp, pp, lam, tau) : LpPar), n, d)
  have hB := RunsLe.pure lpB ((((sp, lp, pp, lam, tau) : LpPar), n, d), [(encode s : Data)])
  have hC := RunsLe.pure lpC ((((sp, lp, pp, lam, tau) : LpPar), n, d), unary s)
  have hD := RunsLe.pure lpD (lpSt sp lp pp lam tau n d s)
  have hE := RunsLe.pure lpE (lpSt sp lp pp lam tau n d s,
    (lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁)
  have hF := RunsLe.pure lpF (lpPads ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁)
      (Repetition.reps lam tau n),
    (lpPQs (lpSt sp lp pp lam tau n d s) ((lpLenQs (lpSt sp lp pp lam tau n d s)).map f₁)).map f₂)
  simp only [lpA_apply, lpB_apply, lpC_apply, lpD_apply, lpE_apply, lpF_apply, encode_prod,
    encode_list_data, Detyping.Program.readNat_encode, List.headD_cons, length_unary]
    at hA hB hC hD hE hF
  simp only [encode_prod, encode_list_data, List.map_cons, List.map_nil] at h1 h2 h3 h4 h5 h6
  have wF := lpF.closed
  have w11 := withCtx_wellScoped (mapCall_wellScoped hU)
  have w10 := seq_wellScoped w11 wF
  have w9 := seq_wellScoped lpE.closed w10
  have w8 := seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU)) w9
  have w7 := seq_wellScoped lpD.closed w8
  have w6 := seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped) w7
  have w5 := seq_wellScoped (withCtx_wellScoped dimProg_wellScoped) w6
  have w4 := seq_wellScoped lpC.closed w5
  have w3 := seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped) w4
  have w2 := seq_wellScoped lpB.closed w3
  have w1 := seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU)) w2
  have c11 := RunsLe.seq wF h6 hF
  have c10 := RunsLe.seq w10 hE c11
  have c9 := RunsLe.seq w9 h5 c10
  have c8 := RunsLe.seq w8 hD c9
  have c7 := RunsLe.seq w7 h4 c8
  have c6 := RunsLe.seq w6 h3 c7
  have c5 := RunsLe.seq w5 hC c6
  have c4 := RunsLe.seq w4 h2 c5
  have c3 := RunsLe.seq w3 hB c4
  have c2 := RunsLe.seq w2 h1 c3
  have c1 := RunsLe.seq w1 hA c2
  simp only [encode_prod, encode_list_data]
  refine c1.mono ?_
  unfold lpCoreCost
  simp only [List.length_singleton, encode_prod, encode_list_data, List.map_cons, List.map_nil,
    toUnaryCost]
  omega

/-- **Inversion of the core**: when the dimension query is answered by `s`, a halting run ran
`L̄` on every length query and `P̄` on every query its results determine, and output the
padded constraints. -/
theorem lpCore_inv {univ : Prog} (hU : univ.WellScoped 1) (sp lp pp : Prog) (lam tau n : ℕ)
    (d : Data) (s : ℕ) {td : ℕ}
    (hdim : univ.Runs (.cons (encode sp) (encode (n, CL.Sampler.Query.dimension))) (encode s) td)
    {r : Data} {t : ℕ}
    (h : (lpCore univ).Runs (encode (((sp, lp, pp, lam, tau) : LpPar), n, d)) r t) :
    ∃ rs₁ rs₂ : List Data,
      List.Forall₂ (fun q r => ∃ t', univ.Runs (.cons (encode lp) q) r t')
        (lpLenQs (lpSt sp lp pp lam tau n d s)) rs₁ ∧
      List.Forall₂ (fun q r => ∃ t', univ.Runs (.cons (encode pp) q) r t')
        (lpPQs (lpSt sp lp pp lam tau n d s) rs₁) rs₂ ∧
      r = encode (lpOut (lpPads rs₁ (Repetition.reps lam tau n)) rs₂) := by
  have wF := lpF.closed
  have w11 := withCtx_wellScoped (mapCall_wellScoped hU)
  have w10 := seq_wellScoped w11 wF
  have w9 := seq_wellScoped lpE.closed w10
  have w8 := seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU)) w9
  have w7 := seq_wellScoped lpD.closed w8
  have w6 := seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped) w7
  have w5 := seq_wellScoped (withCtx_wellScoped dimProg_wellScoped) w6
  have w4 := seq_wellScoped lpC.closed w5
  have w3 := seq_wellScoped (withCtx_wellScoped toUnaryProg_wellScoped) w4
  have w2 := seq_wellScoped lpB.closed w3
  have w1 := seq_wellScoped (withCtx_wellScoped (mapCall_wellScoped hU)) w2
  -- the dimension query
  obtain ⟨t₁, h⟩ := seq_pure_inv lpA w1 _ h
  simp only [lpA_apply, encode_prod, encode_list_data] at h
  obtain ⟨v, s₀, t₂, e₀, hm, h⟩ := seq_inv w2 h
  obtain ⟨r₁, tm, -, hm₁, rfl⟩ := withCtx_inv (mapCall_wellScoped hU) hm
  obtain ⟨rs₀, hrs₀, rfl⟩ := mapCall_inv hU _ _ hm₁
  obtain ⟨r₀, ⟨td', hd⟩, hnil⟩ : ∃ r₀, (∃ t', univ.Runs (.cons (encode sp)
      (encode (n, CL.Sampler.Query.dimension))) r₀ t') ∧ rs₀ = [r₀] := by
    rcases hrs₀ with _ | ⟨h₀, hrest⟩
    cases hrest
    exact ⟨_, h₀, rfl⟩
  subst hnil
  obtain ⟨rfl, -⟩ := Eval.deterministic hd hdim
  -- the dimension and `k` in unary
  obtain ⟨t₃, h⟩ := seq_pure_inv lpB w3 ((((sp, lp, pp, lam, tau) : LpPar), n, d),
    [(encode s : Data)]) h
  simp only [lpB_apply, Detyping.Program.readNat_encode, List.headD_cons, encode_prod] at h
  obtain ⟨tu, -, hu⟩ := toUnaryProg_runs s
  obtain ⟨t₄, h⟩ := seq_det_inv w4 (withCtx_runs toUnaryProg_wellScoped
    (encode ((((sp, lp, pp, lam, tau) : LpPar), n, d) : LpIn)) hu) h
  obtain ⟨t₅, h⟩ := seq_pure_inv lpC w5 ((((sp, lp, pp, lam, tau) : LpPar), n, d), unary s)
    (by rw [← encode_unary] at h; exact h)
  simp only [lpC_apply, encode_prod] at h
  obtain ⟨tk, -, hk⟩ := Repeat.dimProg_runs_encode lam tau n 1
  rw [mul_one] at hk
  obtain ⟨t₆, h⟩ := seq_det_inv w6 (withCtx_runs dimProg_wellScoped
    (encode (((((sp, lp, pp, lam, tau) : LpPar), n, d) : LpIn), unary s))
    (b := encode ((1 : ℕ), lam, n, tau)) hk) (by simpa only [encode_prod] using h)
  obtain ⟨tu', -, hu'⟩ := toUnaryProg_runs (Repetition.reps lam tau n)
  obtain ⟨t₇, h⟩ := seq_det_inv w7 (withCtx_runs toUnaryProg_wellScoped
    (encode (((((sp, lp, pp, lam, tau) : LpPar), n, d) : LpIn), unary s)) hu') h
  -- the calls to `L̄`
  obtain ⟨t₈, h⟩ := seq_pure_inv lpD w8 (lpSt sp lp pp lam tau n d s)
    (by rw [← encode_unary] at h; exact h)
  simp only [lpD_apply, encode_prod, encode_list_data] at h
  obtain ⟨v, s₁, t₉, e₁, hm, h⟩ := seq_inv w9 h
  obtain ⟨r₂, tm₂, -, hm₂, rfl⟩ := withCtx_inv (mapCall_wellScoped hU) hm
  obtain ⟨rs₁, hrs₁, rfl⟩ := mapCall_inv hU _ _ hm₂
  -- the calls to `P̄`
  obtain ⟨t₁₀, h⟩ := seq_pure_inv lpE w10 (lpSt sp lp pp lam tau n d s, rs₁) h
  simp only [lpE_apply, encode_prod, encode_list_data, length_unary] at h
  obtain ⟨v, s₂, t₁₁, e₂, hm, h⟩ := seq_inv wF h
  obtain ⟨r₃, tm₃, -, hm₃, rfl⟩ := withCtx_inv (mapCall_wellScoped hU) hm
  obtain ⟨rs₂, hrs₂, rfl⟩ := mapCall_inv hU _ _ hm₃
  refine ⟨rs₁, rs₂, hrs₁, hrs₂, ?_⟩
  obtain ⟨tF, -, hF⟩ := lpF.computes (lpPads rs₁ (Repetition.reps lam tau n), rs₂)
  have := (Eval.deterministic h hF).1
  simpa using this

end MIPRE.Tailored.RepProg

end

/- MIPRE.Tailored.Repeat.LpSpec -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The repeated linear-constraints processor meets its specification

`RepSpec.lp_iff` for `repLp` (issue #280, P2b): at good questions and readable answers of the
right lengths, the processor halts exactly when every coordinate's processor does, and then
outputs the product's constraints. The lengths the program reads off the calculator's outputs are
the coordinates' (`lensOf_quarter`), so its twelve lengths at a coordinate are those of
`TailoredGame.padCons` (`lens_lpPads`), its queries to the input processor are the
coordinates' (`lpPQs_eq`), and its output is the product's constraints (`lpOut_eq`).
-/

namespace MIPRE.Tailored.RepProg

open Cost Cost.Data Cost.Prog Cost.PolyTimeFun CL Calls Finset

/-! ## Lengths of the scans -/

theorem length_flatten_unary (L : List Unary) : L.flatten.length = (L.map List.length).sum :=
  List.length_flatten

/-- The lengths of the triple at a position: the sum before, the length at, the sum after. -/
theorem lens_triples (L : List Unary) (i : ℕ) (hi : i < L.length) :
    ((triples L)[i]'(by simpa [triples] using hi)).map List.length =
      [((L.map List.length).take i).sum, (L.map List.length)[i]'(by simpa using hi),
        ((L.map List.length).drop (i + 1)).sum] := by
  simp [triples, length_flatten_unary, List.map_take, List.map_drop, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem hi]

@[simp] theorem length_triples (L : List Unary) : (triples L).length = L.length := by
  simp [triples]

@[simp] theorem length_padData (A B C D : List Unary) :
    (padData A B C D).length = min (min A.length B.length) (min C.length D.length) := by
  simp [padData]

theorem getElem_padData (A B C D : List Unary) (i : ℕ) (h : i < (padData A B C D).length) :
    (padData A B C D)[i] =
      (triples A)[i]'(by simp at h; simp; omega) ++ (triples B)[i]'(by simp at h; simp; omega) ++
        ((triples C)[i]'(by simp at h; simp; omega) ++ (triples D)[i]'(by simp at h; simp; omega)) := by
  simp [padData]

/-! ## Sums over the coordinates -/

theorem sum_take_ofFn_eq {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    ((List.ofFn f).take i).sum = ∑ j ∈ univ.filter (· < i), f j := by
  rw [List.sum_take_ofFn]
  rfl

theorem sum_drop_ofFn_eq {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    ((List.ofFn f).drop (i + 1)).sum = (∑ j, f j) - ((∑ j ∈ univ.filter (· < i), f j) + f i) := by
  have h1 := List.sum_take_add_sum_drop (List.ofFn f) (i + 1)
  have h2 : ((List.ofFn f).take (i + 1)).sum = (∑ j ∈ univ.filter (· < i), f j) + f i := by
    rw [List.sum_take_succ _ _ (by simpa using i.isLt), sum_take_ofFn_eq]
    simp
  rw [List.sum_ofFn] at h1
  omega

/-! ## Quarters -/

theorem quarter_append (A B C D : List Data) {k : ℕ} (hA : A.length = k)
    (hB : B.length = k) (hC : C.length = k) (hD : D.length = k) :
    quarter (A ++ B ++ (C ++ D)) k 0 = A ∧ quarter (A ++ B ++ (C ++ D)) k 1 = B ∧
      quarter (A ++ B ++ (C ++ D)) k 2 = C ∧ quarter (A ++ B ++ (C ++ D)) k 3 = D := by
  subst hA
  have e1 : A.drop (A.length + A.length + A.length) = [] := List.drop_of_length_le (by omega)
  have e2 : B.drop (A.length + A.length) = [] := List.drop_of_length_le (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [quarter, List.drop_append, List.take_append, hB, hC, hD, two_mul, e1, e2,
      show 3 * A.length = A.length + A.length + A.length by ring]

theorem forall₂_quarter {R : Data → Data → Prop} {l₁ l₂ : List Data}
    (h : List.Forall₂ R l₁ l₂) (k j : ℕ) : List.Forall₂ R (quarter l₁ k j) (quarter l₂ k j) :=
  List.forall₂_take _ (List.forall₂_drop _ h)

section Spec

variable {ℓ : ℕ} (V : TailoredVerifier ℓ) (lam tau : ℕ)

open TailoredVerifier

/-- The calls to the input calculator answered, the lengths read off the results are the
coordinates'. -/
theorem lens_lensOf (n : ℕ) (b : Bool) :
    ∀ (bl : List BitStr) (rs : List Data), (∀ xi ∈ bl, ∃ k, LenIs V.len n xi b k) →
      List.Forall₂ (fun q r => ∃ t, selfUniversal.univ.Runs (.cons (encode V.len.prog) q) r t)
        (bl.map fun xi => encode (n, xi, b)) rs →
      (lensOf rs).map List.length = bl.map fun xi => V.lenOf n xi b
  | [], _, _, h => by cases h; rfl
  | xi :: bl, _, hb, .cons ⟨t, hr⟩ hrest => by
    rename_i r rs
    have ih := lens_lensOf n b bl rs (fun x hx => hb x (by simp [hx])) hrest
    obtain ⟨t', h'⟩ := selfUniversal.halts_of _ _ _ _ hr
    have hL : LenIs V.len n xi b (spineList r).length := ⟨t', r, h', rfl⟩
    have hdef := hb xi (by simp)
    have hlen : V.lenOf n xi b = (spineList r).length := by
      unfold lenOf; rw [dif_pos hdef]; exact hdef.choose_spec.unique hL
    simp only [lensOf, List.map_cons, List.map_map] at ih ⊢
    rw [← ih, hlen]
    simp [Function.comp_def, length_unary, rawList_eq_spineList]

/-- The padding by twelve lengths is the padding of the product. -/
theorem padWithL_eq {X : Type*} [Fintype X] (G : TailoredGame X) {k : ℕ} (x y : Fin k → X) (i : Fin k)
    (p : List Unary) (hp : p.map List.length = [G.preR x i, G.lenR (x i), G.sufR x i,
      G.preL x i, G.lenL (x i), G.sufL x i, G.preR y i, G.lenR (y i), G.sufR y i, G.preL y i,
      G.lenL (y i), G.sufL y i]) (c : BitStr) :
    padWithL p c = G.padCons x y i c := by
  have h : ∀ j, (p.getD j []).length = (p.map List.length).getD j 0 := by
    clear hp
    induction p with
    | nil => intro j; simp
    | cons u p ih =>
      intro j
      cases j with
      | zero => simp
      | succ j => simp only [List.getD_cons_succ, List.map_cons]; exact ih j
  simp only [padWithL, h, hp, TailoredGame.padCons, TailoredGame.len, List.getD_cons_succ,
    List.getD_cons_zero, TailoredGame.zeros, List.append_assoc, Nat.add_assoc]

variable (n : ℕ) (x y : Fin (K lam tau n * V.sampler.dim n) → 𝔽₂) (aR bR : BitStr)

/-- The state of the processor at `(n, x, y, a^R, b^R)`. -/
noncomputable abbrev specSt : LpSt :=
  lpSt V.sampler.prog V.len.prog V.lp.prog lam tau n (encode (toBits x, toBits y, aR, bR))
    (V.sampler.dim n)

theorem blocksX_specSt :
    blocksX (specSt V lam tau n x y aR bR) = List.ofFn fun i => toBits (qc V lam tau n x i) := by
  simp only [blocksX, (read_encode _ _ _ _).1, length_unary, blocks_toBits]

theorem blocksY_specSt :
    blocksY (specSt V lam tau n x y aR bR) = List.ofFn fun i => toBits (qc V lam tau n y i) := by
  simp only [blocksY, (read_encode _ _ _ _).2.1, length_unary, blocks_toBits]

/-- The calls to `L̄` answered by `rs₁`, the four quarters of lengths. -/
theorem lens_quarters (hx : ∀ i, V.LenDefined n (toBits (qc V lam tau n x i)))
    (hy : ∀ i, V.LenDefined n (toBits (qc V lam tau n y i))) (rs₁ : List Data)
    (hrs : List.Forall₂ (fun q r => ∃ t, selfUniversal.univ.Runs (.cons (encode V.len.prog) q) r t)
      (lpLenQs (specSt V lam tau n x y aR bR)) rs₁) :
    (lensOf (quarter rs₁ (K lam tau n) 0)).map List.length =
        List.ofFn (fun i => (V.tgame n).lenR (qEquiv V lam tau n x i)) ∧
      (lensOf (quarter rs₁ (K lam tau n) 1)).map List.length =
        List.ofFn (fun i => (V.tgame n).lenL (qEquiv V lam tau n x i)) ∧
      (lensOf (quarter rs₁ (K lam tau n) 2)).map List.length =
        List.ofFn (fun i => (V.tgame n).lenR (qEquiv V lam tau n y i)) ∧
      (lensOf (quarter rs₁ (K lam tau n) 3)).map List.length =
        List.ofFn (fun i => (V.tgame n).lenL (qEquiv V lam tau n y i)) := by
  have hq : lpLenQs (specSt V lam tau n x y aR bR) =
      ((List.ofFn fun i => toBits (qc V lam tau n x i)).map (fun xi => encode (n, xi, false)) ++
        (List.ofFn fun i => toBits (qc V lam tau n x i)).map (fun xi => encode (n, xi, true))) ++
      ((List.ofFn fun i => toBits (qc V lam tau n y i)).map (fun xi => encode (n, xi, false)) ++
        (List.ofFn fun i => toBits (qc V lam tau n y i)).map (fun xi => encode (n, xi, true))) := by
    simp only [lpLenQs, lenQueries, blocksX_specSt, blocksY_specSt]
  obtain ⟨q0, q1, q2, q3⟩ := quarter_append
    ((List.ofFn fun i => toBits (qc V lam tau n x i)).map (fun xi => encode (n, xi, false)))
    ((List.ofFn fun i => toBits (qc V lam tau n x i)).map (fun xi => encode (n, xi, true)))
    ((List.ofFn fun i => toBits (qc V lam tau n y i)).map (fun xi => encode (n, xi, false)))
    ((List.ofFn fun i => toBits (qc V lam tau n y i)).map (fun xi => encode (n, xi, true)))
    (k := K lam tau n) (by simp) (by simp) (by simp) (by simp)
  rw [hq] at hrs
  have hgx : ∀ b, ∀ xi ∈ List.ofFn (fun i => toBits (qc V lam tau n x i)),
      ∃ k, LenIs V.len n xi b k := by
    intro b xi h; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h; exact hx i b
  have hgy : ∀ b, ∀ xi ∈ List.ofFn (fun i => toBits (qc V lam tau n y i)),
      ∃ k, LenIs V.len n xi b k := by
    intro b xi h; obtain ⟨i, rfl⟩ := List.mem_ofFn.1 h; exact hy i b
  have r0 := forall₂_quarter hrs (K lam tau n) 0
  have r1 := forall₂_quarter hrs (K lam tau n) 1
  have r2 := forall₂_quarter hrs (K lam tau n) 2
  have r3 := forall₂_quarter hrs (K lam tau n) 3
  rw [q0] at r0; rw [q1] at r1; rw [q2] at r2; rw [q3] at r3
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [lens_lensOf V n false _ _ (hgx false) r0, List.map_ofFn]; rfl
  · rw [lens_lensOf V n true _ _ (hgx true) r1, List.map_ofFn]; rfl
  · rw [lens_lensOf V n false _ _ (hgy false) r2, List.map_ofFn]; rfl
  · rw [lens_lensOf V n true _ _ (hgy true) r3, List.map_ofFn]; rfl

/-- **The twelve lengths of every coordinate** are those of the product's padding. -/
theorem lens_lpPads (hx : ∀ i, V.LenDefined n (toBits (qc V lam tau n x i)))
    (hy : ∀ i, V.LenDefined n (toBits (qc V lam tau n y i))) (rs₁ : List Data)
    (hrs : List.Forall₂ (fun q r => ∃ t, selfUniversal.univ.Runs (.cons (encode V.len.prog) q) r t)
      (lpLenQs (specSt V lam tau n x y aR bR)) rs₁) :
    (lpPads rs₁ (K lam tau n)).length = K lam tau n ∧ ∀ i : Fin (K lam tau n),
      ((lpPads rs₁ (K lam tau n)).getD i []).map List.length =
        [(V.tgame n).preR (qEquiv V lam tau n x) i, (V.tgame n).lenR (qEquiv V lam tau n x i),
          (V.tgame n).sufR (qEquiv V lam tau n x) i, (V.tgame n).preL (qEquiv V lam tau n x) i,
          (V.tgame n).lenL (qEquiv V lam tau n x i), (V.tgame n).sufL (qEquiv V lam tau n x) i,
          (V.tgame n).preR (qEquiv V lam tau n y) i, (V.tgame n).lenR (qEquiv V lam tau n y i),
          (V.tgame n).sufR (qEquiv V lam tau n y) i, (V.tgame n).preL (qEquiv V lam tau n y) i,
          (V.tgame n).lenL (qEquiv V lam tau n y i), (V.tgame n).sufL (qEquiv V lam tau n y) i] := by
  obtain ⟨h0, h1, h2, h3⟩ := lens_quarters V lam tau n x y aR bR hx hy rs₁ hrs
  have l0 := congrArg List.length h0
  have l1 := congrArg List.length h1
  have l2 := congrArg List.length h2
  have l3 := congrArg List.length h3
  simp only [List.length_map, List.length_ofFn] at l0 l1 l2 l3
  have hlen : (lpPads rs₁ (K lam tau n)).length = K lam tau n := by
    simp [lpPads, l0, l1, l2, l3]
  refine ⟨hlen, fun i => ?_⟩
  have hi : (i : ℕ) < (lpPads rs₁ (K lam tau n)).length := by rw [hlen]; exact i.isLt
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  simp only [lpPads] at hi ⊢
  rw [getElem_padData, List.map_append, List.map_append, List.map_append,
    lens_triples (lensOf (quarter rs₁ (K lam tau n) 0)) i (by omega),
    lens_triples (lensOf (quarter rs₁ (K lam tau n) 1)) i (by omega),
    lens_triples (lensOf (quarter rs₁ (K lam tau n) 2)) i (by omega),
    lens_triples (lensOf (quarter rs₁ (K lam tau n) 3)) i (by omega)]
  simp only [h0, h1, h2, h3, sum_take_ofFn_eq, sum_drop_ofFn_eq, List.getElem_ofFn,
    List.cons_append, List.nil_append]
  rfl

theorem length_getD_of_lens {p : List Unary} {l : List ℕ} (hp : p.map List.length = l) (j : ℕ) :
    (p.getD j []).length = l.getD j 0 := by
  subst hp
  induction p generalizing j with
  | nil => simp
  | cons u p ih =>
    cases j with
    | zero => simp
    | succ j => simp only [List.getD_cons_succ, List.map_cons]; exact ih j

/-- **The queries to the input processor** are the coordinates'. -/
theorem lpPQs_eq (hx : ∀ i, V.LenDefined n (toBits (qc V lam tau n x i)))
    (hy : ∀ i, V.LenDefined n (toBits (qc V lam tau n y i))) (rs₁ : List Data)
    (hrs : List.Forall₂ (fun q r => ∃ t, selfUniversal.univ.Runs (.cons (encode V.len.prog) q) r t)
      (lpLenQs (specSt V lam tau n x y aR bR)) rs₁) :
    lpPQs (specSt V lam tau n x y aR bR) rs₁ = List.ofFn fun i =>
      encode (n, toBits (qc V lam tau n x i), toBits (qc V lam tau n y i),
        (V.tgame n).coordR (qEquiv V lam tau n x) aR i,
        (V.tgame n).coordR (qEquiv V lam tau n y) bR i) := by
  obtain ⟨hlen, hpad⟩ := lens_lpPads V lam tau n x y aR bR hx hy rs₁ hrs
  obtain ⟨-, -, hA, hB⟩ := read_encode (toBits x) (toBits y) aR bR
  apply List.ext_getElem
  · simp [lpPQs, lpQueries, blocksX_specSt, blocksY_specSt, hlen]
  intro i h₁ h₂
  have hi : i < K lam tau n := by simpa using h₂
  have hp := hpad ⟨i, hi⟩
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hp
  simp only [lpPQs, lpQueries, List.getElem_map, List.getElem_zip, blocksX_specSt,
    blocksY_specSt, List.getElem_ofFn, lpQuery, hA, hB, length_unary]
  have hp' : ((lpPads rs₁ (K lam tau n))[i]).map List.length = _ := hp
  rw [length_getD_of_lens hp' 0, length_getD_of_lens hp' 1, length_getD_of_lens hp' 6,
    length_getD_of_lens hp' 7]
  rfl

/-- **The output** is the padded constraints of the coordinates. -/
theorem lpOut_eq (hx : ∀ i, V.LenDefined n (toBits (qc V lam tau n x i)))
    (hy : ∀ i, V.LenDefined n (toBits (qc V lam tau n y i))) (rs₁ : List Data)
    (hrs : List.Forall₂ (fun q r => ∃ t, selfUniversal.univ.Runs (.cons (encode V.len.prog) q) r t)
      (lpLenQs (specSt V lam tau n x y aR bR)) rs₁) (rs₂ : List Data)
    (h₂ : rs₂.length = K lam tau n) :
    lpOut (lpPads rs₁ (K lam tau n)) rs₂ = (List.finRange (K lam tau n)).flatMap
      fun (i : Fin (K lam tau n)) => (bitsListD (rs₂.getD (i : ℕ) .nil)).map
        ((V.tgame n).padCons (qEquiv V lam tau n x) (qEquiv V lam tau n y) i) := by
  obtain ⟨hlen, hpad⟩ := lens_lpPads V lam tau n x y aR bR hx hy rs₁ hrs
  rw [lpOut, List.flatMap_def]
  congr 1
  apply List.ext_getElem
  · simp [hlen, h₂]
  intro i h₁ h₃
  have hi : i < K lam tau n := by simpa using h₃
  have hp := hpad ⟨i, hi⟩
  simp only [List.getElem_map, List.getElem_zip, List.getElem_finRange]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at hp
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  exact List.map_congr_left fun c _ => padWithL_eq _ _ _ _ _ hp c

end Spec

/-! ## The processor -/

/-- The program of the repeated processor: the core with `(S̄, L̄, P̄, λ, τ)` stored. -/
noncomputable def repLpProg (sp lp pp : Prog) (lam tau : ℕ) : Prog :=
  hardcode (lpCore selfUniversal.univ) (encode ((sp, lp, pp, lam, tau) : LpPar))

/-- **The repeated linear-constraints processor.** -/
noncomputable def repLp {ℓ : ℕ} (S : CL.Sampler ℓ) (L P : Decider) (lam tau : ℕ) : Decider :=
  ⟨repLpProg S.prog L.prog P.prog lam tau,
    hardcode_wellScoped (lpCore_wellScoped selfUniversal.closed) _⟩

/-! ## The specification -/

open Classical in
/-- A result of `univ` on `(c, q)`, when there is one. -/
noncomputable def chooseRun (c q : Data) : Data :=
  if h : ∃ r t, selfUniversal.univ.Runs (.cons c q) r t then h.choose else .nil

theorem chooseRun_spec {c q : Data} (h : ∃ r t, selfUniversal.univ.Runs (.cons c q) r t) :
    ∃ t, selfUniversal.univ.Runs (.cons c q) (chooseRun c q) t := by
  unfold chooseRun
  rw [dif_pos h]
  exact h.choose_spec

theorem forall₂_map_self {α β : Type*} {R : α → β → Prop} (f : α → β) :
    ∀ {l : List α}, (∀ a ∈ l, R a (f a)) → List.Forall₂ R l (l.map f)
  | [], _ => .nil
  | a :: l, h => .cons (h a (by simp)) (forall₂_map_self f fun b hb => h b (by simp [hb]))

theorem mem_lenQueries {n : ℕ} {bl : List BitStr} {q : Data} (h : q ∈ lenQueries n bl) :
    ∃ xi ∈ bl, ∃ b : Bool, q = encode (n, xi, b) := by
  unfold lenQueries at h
  rw [List.mem_append, List.mem_map, List.mem_map] at h
  rcases h with ⟨xi, hxi, rfl⟩ | ⟨xi, hxi, rfl⟩
  · exact ⟨xi, hxi, false, rfl⟩
  · exact ⟨xi, hxi, true, rfl⟩

section Spec

variable {ℓ : ℕ} (V : TailoredVerifier ℓ) (lam tau : ℕ)

open TailoredVerifier

/-- **`RepSpec.lp_iff`** for the repeated processor. -/
theorem repLp_lpIs_iff (n : ℕ) (x y : Fin (K lam tau n * V.sampler.dim n) → 𝔽₂) (aR bR : BitStr)
    (hx : ∀ i, V.LenDefined n (toBits (qc V lam tau n x i)))
    (hy : ∀ i, V.LenDefined n (toBits (qc V lam tau n y i))) (cs : List BitStr) :
    LpIs (repLp V.sampler V.len V.lp lam tau) n (toBits x) (toBits y) aR bR cs ↔
      (∀ i, ∃ c, LpIs V.lp n (toBits (qc V lam tau n x i)) (toBits (qc V lam tau n y i))
        ((V.tgame n).coordR (qEquiv V lam tau n x) aR i)
        ((V.tgame n).coordR (qEquiv V lam tau n y) bR i) c) ∧
      cs = ((V.tgame n).repeat (K lam tau n)).cons (qEquiv V lam tau n x)
        (qEquiv V lam tau n y) aR bR := by
  obtain ⟨td, hd⟩ := dim_univ V n
  -- the queries of a coordinate, and what its processor's output is
  set qP : Fin (K lam tau n) → Data := fun i =>
    encode (n, toBits (qc V lam tau n x i), toBits (qc V lam tau n y i),
      (V.tgame n).coordR (qEquiv V lam tau n x) aR i,
      (V.tgame n).coordR (qEquiv V lam tau n y) bR i) with hqP
  have hprod : ((V.tgame n).repeat (K lam tau n)).cons (qEquiv V lam tau n x)
      (qEquiv V lam tau n y) aR bR = (List.finRange (K lam tau n)).flatMap fun i =>
        (V.consOf n (toBits (qc V lam tau n x i)) (toBits (qc V lam tau n y i))
          ((V.tgame n).coordR (qEquiv V lam tau n x) aR i)
          ((V.tgame n).coordR (qEquiv V lam tau n y) bR i)).map
        ((V.tgame n).padCons (qEquiv V lam tau n x) (qEquiv V lam tau n y) i) := rfl
  -- a run of `P̄` on a coordinate's query gives its constraints
  have hcoord : ∀ i r, (∃ t, selfUniversal.univ.Runs (.cons (encode V.lp.prog) (qP i)) r t) →
      V.consOf n (toBits (qc V lam tau n x i)) (toBits (qc V lam tau n y i))
          ((V.tgame n).coordR (qEquiv V lam tau n x) aR i)
          ((V.tgame n).coordR (qEquiv V lam tau n y) bR i) = bitsListD r ∧
        LpIs V.lp n (toBits (qc V lam tau n x i)) (toBits (qc V lam tau n y i))
          ((V.tgame n).coordR (qEquiv V lam tau n x) aR i)
          ((V.tgame n).coordR (qEquiv V lam tau n y) bR i) (bitsListD r) := by
    intro i r ⟨t, hr⟩
    obtain ⟨t', h'⟩ := selfUniversal.halts_of _ _ _ _ hr
    have hl : LpIs V.lp n (toBits (qc V lam tau n x i)) (toBits (qc V lam tau n y i))
        ((V.tgame n).coordR (qEquiv V lam tau n x) aR i)
        ((V.tgame n).coordR (qEquiv V lam tau n y) bR i) (bitsListD r) := ⟨t', r, h', rfl⟩
    exact ⟨consOf_eq_of V (hx i) (hy i) hl, hl⟩
  constructor
  · rintro ⟨t, r, hr, rfl⟩
    obtain ⟨t', -, hc⟩ := hardcode_time_rev (lpCore_wellScoped selfUniversal.closed) hr
    obtain ⟨rs₁, rs₂, hrs₁, hrs₂, rfl⟩ := lpCore_inv selfUniversal.closed V.sampler.prog
      V.len.prog V.lp.prog lam tau n (encode (toBits x, toBits y, aR, bR)) (V.sampler.dim n) hd
      (r := r) (t := t') hc
    rw [lpPQs_eq V lam tau n x y aR bR hx hy rs₁ hrs₁] at hrs₂
    have hl₂ : rs₂.length = K lam tau n := by simpa using hrs₂.length_eq.symm
    have hget : ∀ i : Fin (K lam tau n), ∃ t, selfUniversal.univ.Runs
        (.cons (encode V.lp.prog) (qP i)) (rs₂.getD i .nil) t := by
      intro i
      obtain ⟨-, hall⟩ := List.forall₂_iff_get.1 hrs₂
      have := hall i (by simp) (by rw [hl₂]; exact i.isLt)
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl₂]; exact i.isLt),
        Option.getD_some]
      simpa [qP] using this
    refine ⟨fun i => ⟨_, (hcoord i _ (hget i)).2⟩, ?_⟩
    rw [bitsListD_encode, lpOut_eq V lam tau n x y aR bR hx hy rs₁ hrs₁ rs₂ hl₂, hprod]
    refine List.flatMap_congr fun i _ => ?_
    rw [(hcoord i _ (hget i)).1]
  · rintro ⟨hc, rfl⟩
    have hf₁ : ∀ q ∈ lpLenQs (specSt V lam tau n x y aR bR), ∃ t, selfUniversal.univ.Runs
        (.cons (encode V.len.prog) q) (chooseRun (encode V.len.prog) q) t := by
      intro q hq
      apply chooseRun_spec
      have hq' : q ∈ lenQueries n (List.ofFn fun i => toBits (qc V lam tau n x i)) ∨
          q ∈ lenQueries n (List.ofFn fun i => toBits (qc V lam tau n y i)) := by
        simpa only [lpLenQs, blocksX_specSt, blocksY_specSt, List.mem_append] using hq
      rcases hq' with h | h <;>
      · obtain ⟨xi, hxi, b, rfl⟩ := mem_lenQueries h
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hxi
        first
          | obtain ⟨k, t, dd, hrun, -⟩ := hx i b
            obtain ⟨t', -, hu⟩ := selfUniversal.time_le _ _ _ _ hrun
            exact ⟨_, _, hu⟩
          | obtain ⟨k, t, dd, hrun, -⟩ := hy i b
            obtain ⟨t', -, hu⟩ := selfUniversal.time_le _ _ _ _ hrun
            exact ⟨_, _, hu⟩
    have hrs₁ := forall₂_map_self (R := fun q r => ∃ t, selfUniversal.univ.Runs
      (.cons (encode V.len.prog) q) r t) _ hf₁
    have hPQ := lpPQs_eq V lam tau n x y aR bR hx hy _ hrs₁
    have hf₂ : ∀ q ∈ lpPQs (specSt V lam tau n x y aR bR)
        ((lpLenQs (specSt V lam tau n x y aR bR)).map (chooseRun (encode V.len.prog))),
        ∃ t, selfUniversal.univ.Runs (.cons (encode V.lp.prog) q)
          (chooseRun (encode V.lp.prog) q) t := by
      intro q hq
      rw [hPQ] at hq
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
      apply chooseRun_spec
      obtain ⟨c, t, dd, hrun, -⟩ := hc i
      obtain ⟨t', -, hu⟩ := selfUniversal.time_le _ _ _ _ hrun
      exact ⟨_, _, hu⟩
    obtain ⟨T₁, hT₁⟩ := Repeat.exists_uniform_bound _ (fun q t => selfUniversal.univ.Runs
      (.cons (encode V.len.prog) q) (chooseRun (encode V.len.prog) q) t) hf₁
    obtain ⟨T₂, hT₂⟩ := Repeat.exists_uniform_bound _ (fun q t => selfUniversal.univ.Runs
      (.cons (encode V.lp.prog) q) (chooseRun (encode V.lp.prog) q) t) hf₂
    obtain ⟨t₀, -, h₀⟩ := lpCore_runsLe selfUniversal.closed V.sampler.prog V.len.prog V.lp.prog
      lam tau n (encode (toBits x, toBits y, aR, bR)) (V.sampler.dim n) ⟨td, le_rfl, hd⟩
      (chooseRun (encode V.len.prog)) (chooseRun (encode V.lp.prog)) T₁ _ T₂ _ hT₁ le_rfl hT₂
      le_rfl
    refine ⟨_, _, hardcode_time (lpCore_wellScoped selfUniversal.closed) h₀, ?_⟩
    rw [bitsListD_encode, lpOut_eq V lam tau n x y aR bR hx hy _ hrs₁ _ (by simp [hPQ]), hprod]
    refine List.flatMap_congr fun i _ => ?_
    have hgi : ((lpPQs (specSt V lam tau n x y aR bR) ((lpLenQs (specSt V lam tau n x y aR bR)).map
        (chooseRun (encode V.len.prog)))).map (chooseRun (encode V.lp.prog))).getD i .nil =
        chooseRun (encode V.lp.prog) (qP i) := by
      rw [hPQ, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp), Option.getD_some]
      simp [qP]
    rw [hgi, (hcoord i _ (chooseRun_spec ?_)).1]
    obtain ⟨c, t, dd, hrun, -⟩ := hc i
    obtain ⟨t', -, hu⟩ := selfUniversal.time_le _ _ _ _ hrun
    exact ⟨_, _, hu⟩

/-- **The repeated programs meet their specification at every index.** -/
theorem repSpec (n : ℕ) :
    RepSpec V lam tau (repLen V.sampler V.len lam tau) (repLp V.sampler V.len V.lp lam tau) n where
  len_eq x hx κ := repLen_lenIs V lam tau n x hx κ
  good_of_len x κ m h i := good_of_repLen V lam tau n x κ m h i
  lp_iff x y aR bR hx hy _ _ cs := repLp_lpIs_iff V lam tau n x y aR bR hx hy cs

end Spec

end MIPRE.Tailored.RepProg

end


