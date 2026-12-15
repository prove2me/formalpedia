-- Prove2me | Definitions.hex_30.hex_60.Def_NCTBatch140
-- name    : NCTBatch140
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:25:05.64579+00:00
-- url     : https://prove2.me/theorems/30604449-87c6-55ad-a0b2-67b0672ead4e
-- title:
--   Size and cost of the halting verifier
-- statement:
--   The decision procedure has branches for simulation, search and compression. Size bounds for their descriptions and a joint cost estimate place the procedure within the budget prescribed by the reduction.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Halting/Paper/Build.lean
--   Companion modules in the same revision include MIPRE.Foundations.Halting.Paper.Decider, MIPRE.Foundations.Halting.Paper.Size, MIPRE.Foundations.Halting.Paper.Cost, MIPRE.Foundations.Halting.Paper.Induction.

import Definitions.hex_8b.hex_08.Def_NCTBatch109
import Definitions.hex_eb.hex_d3.Def_NCTSof19
import Definitions.hex_c4.hex_d0.Def_NCTBatch066
import Definitions.hex_74.hex_8f.Def_NCTSof16
import Definitions.hex_9b.hex_64.Def_NCTBatch078
import Definitions.hex_22.hex_b3.Def_NCTSof18
import Definitions.hex_b1.hex_c1.Def_NCTBatch098

/- MIPRE.Foundations.Halting.Paper.Decider -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# The halting verifier along the paper's route: the decider

Blueprint `lem:halt-construction` in the paper's form (`recursive.tex`, `fig:halt_f`), for the
polynomial-time halting reduction of `planning/polytime-halting.md`. For a machine `M` and a
parameter `λ`, the verifier is

  `Vhalt M λ = Verifier.ofSamplerDecider U (G.sampler λ) (dec M λ)`,

the compressed sampler at `λ` together with the decider `dec M λ`, wrapped in the question-length
check of `def:normal-verifier`. The decider is an efficient Kleene fixed point (`Cost.kleeneFix`)
of the map `d' ↦ hardcode body (encode (M, (λ, d')))`, so that on `(n, x, y, a, b)` it runs
`body` on the pair of its own description `(M, (λ, dec M λ))` and the input, where `body`:

1. runs `M` on the empty input for the budget `Nat.size n` (the clocked universal machine); if
   it halts, **accepts**;
2. otherwise runs the semidecider `S'` of the search branch — "`val*` at level `C₀` of the
   verifier this string describes exceeds `1/2`" (`exists_semL`) — on the description
   `descOf λ (dec M λ)`, for the budget `Nat.size n`; if it halts, **rejects**;
3. otherwise computes the compressed decider `Compress ((S^compr_λ, wrap (dec M λ)), λ)` of its
   own verifier and runs it on the input through the universal machine.

Branch 2 is Lin's search branch, which the criterion route (`Compression.lean`, `decFunV`) has
too: the value form of compression has no base case for soundness, and the search supplies it.
Branches 1 and 3 are the paper's `F`. The reading of `M`'s and the search's budgets as `Nat.size
n` rather than `n` is the criterion's, and costs nothing: the levels of the recursion are
`n, 2 ^ n, …`, along which `Nat.size` grows without bound.

`body` is the program of a polynomial-time function `prep` returning the pair "program to run,
its input" — branch 1 returns the constant-`true` program, branch 2 the constant-`false` one,
branch 3 the compressed decider on the input — followed by one call of the universal machine.
That is what makes the acceptance characterization (`accepts_iff`, blueprint
`lem:dhalt-values`) a matter of running `prep` and reading its output, and what keeps the
accounting (`Paper/Cost.lean`) to `prep`'s time bound plus the universal machine's overhead on
the compressed decider.
-/

namespace MIPRE.Halting

open Cost Cost.Prog Cost.Prog.ProgD Polynomial

variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)

/-! ## Three polynomial-time pieces -/

/-- The description string `descOf λ d` of a pair, as a polynomial-time function: `serProg`. -/
noncomputable def descPoly : PolyTimeFun (ℕ × Prog) BitStr where
  toFun p := descOf p.1 p.2
  code := serProg
  closed := serProg_wellScoped
  timeBound := (C 3 * X + C 2) * (C 16 * X + C 42) + (X + C 2) * (C 5 * X + C 30)
  computes p := by
    obtain ⟨lam, d⟩ := p
    obtain ⟨t, ht, h⟩ := serProg_runs (encode (lam, d))
    refine ⟨t, ?_, h⟩
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
    exact ht

@[simp] theorem descPoly_apply (lam : ℕ) (d : Prog) : descPoly (lam, d) = descOf lam d := rfl

/-- The wrapper's description, as a polynomial-time function of the sampler program and the
inner decider: `wrapBuildProg`. -/
noncomputable def wrapBuild : PolyTimeFun (Prog × Prog) Prog where
  toFun p := wrapCore U.univ p.1 (encode p.2)
  code := wrapBuildProg (encode U.univ)
  closed := wrapBuildProg_wellScoped _
  timeBound := X + C (2 * esize U.univ + wrapNodes + 3)
  computes p := by
    obtain ⟨s, d⟩ := p
    obtain ⟨t, ht, h⟩ := wrapBuildProg_runs (encode U.univ) (encode s) (encode d)
    refine ⟨t, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, esize_prod]
      have e1 : (encode s : Data).size = esize s := rfl
      have e2 : (encode d : Data).size = esize d := rfl
      have e3 : (encode U.univ : Data).size = esize U.univ := rfl
      omega
    · rw [dWrapCore_eq] at h
      exact h

/-- `(λ, d) ↦ wrapCore U.univ (G.samplerProg λ) (encode d)`, the program of the wrapped decider
of the verifier `(S^compr_λ, d)`. -/
noncomputable def wrapPoly : PolyTimeFun (ℕ × Prog) Prog :=
  (wrapBuild U).comp ((G.samplerProg.comp PolyTimeFun.fst).pair PolyTimeFun.snd)

theorem wrapPoly_apply (lam : ℕ) (d : Prog) :
    wrapPoly G U (lam, d) = wrapCore U.univ (G.sampler lam).prog (encode d) := by
  show wrapCore U.univ (G.samplerProg lam) (encode d) = _
  rw [G.samplerProg_eq]

/-- The pair `(n, rest)` as the datum `encode (n, rest)`: the identity program. -/
noncomputable def reencode : PolyTimeFun (ℕ × Data) Data where
  toFun p := encode p
  code := .var 0
  closed := Nat.zero_lt_one
  timeBound := X + 1
  computes p := ⟨esize p + 1, by simp, Eval.var _ _⟩

/-- The program halting with output `true` on every input. -/
def trueProg : Prog := .const (encode true)

/-- The program halting with output `false` on every input. -/
def falseProg : Prog := .const (encode false)

/-- The search program of the pair `(λ, d)`: the semidecider `S'` hard-coded to the description
`descOf λ d`, to be run on the empty input. -/
def searchP (S' : Prog) (lam : ℕ) (d : Prog) : Prog :=
  hardcode (Prog.onLeft S') (encode (descOf lam d))

theorem halts_searchP_iff {S' : Prog} (hS' : S'.WellScoped 1) (lam : ℕ) (d : Prog) :
    Halts (searchP S' lam d) .nil ↔ Halts S' (encode (descOf lam d)) :=
  halts_haltingReduction_iff hS' (descOf lam d)

/-! ## The preparation, and the decider -/

/-- **The three branches**, as a polynomial-time function of the description `(M, (λ, d'))` and
the input `(n, rest)`: the program to run and its input. -/
noncomputable def prep (S' : Prog) :
    PolyTimeFun ((Prog × (ℕ × Prog)) × (ℕ × Data)) (Prog × Data) :=
  PolyTimeFun.ite
    ((PolyTimeFun.haltsWithin UT).comp
      (PolyTimeFun.pair (PolyTimeFun.fst.comp PolyTimeFun.fst)
        (PolyTimeFun.fst.comp PolyTimeFun.snd)))
    (PolyTimeFun.const (trueProg, Data.nil))
    (PolyTimeFun.ite
      ((PolyTimeFun.haltsWithin UT).comp
        (PolyTimeFun.pair
          ((haltingReduction S').comp (descPoly.comp
            (PolyTimeFun.pair ((PolyTimeFun.fst.comp PolyTimeFun.snd).comp PolyTimeFun.fst)
              ((PolyTimeFun.snd.comp PolyTimeFun.snd).comp PolyTimeFun.fst))))
          (PolyTimeFun.fst.comp PolyTimeFun.snd)))
      (PolyTimeFun.const (falseProg, Data.nil))
      (PolyTimeFun.pair
        (G.compress.comp (PolyTimeFun.pair
          (PolyTimeFun.pair
            (G.samplerProg.comp ((PolyTimeFun.fst.comp PolyTimeFun.snd).comp PolyTimeFun.fst))
            ((wrapPoly G U).comp
              (PolyTimeFun.pair ((PolyTimeFun.fst.comp PolyTimeFun.snd).comp PolyTimeFun.fst)
                ((PolyTimeFun.snd.comp PolyTimeFun.snd).comp PolyTimeFun.fst))))
          ((PolyTimeFun.fst.comp PolyTimeFun.snd).comp PolyTimeFun.fst)))
        (reencode.comp PolyTimeFun.snd)))

/-- The compressed decider of the verifier `(S^compr_λ, wrap d)`. -/
noncomputable def comprDec (lam : ℕ) (d : Prog) : Prog :=
  G.compress ((G.samplerProg lam, wrapCore U.univ (G.samplerProg lam) (encode d)), lam)

theorem prep_apply (S' M : Prog) (lam : ℕ) (d : Prog) (n : ℕ) (rest : Data) :
    prep G U UT S' ((M, (lam, d)), (n, rest)) =
      if (evalWithin M .nil (Nat.size n)).isSome then (trueProg, Data.nil)
      else if (evalWithin (searchP S' lam d) .nil (Nat.size n)).isSome then (falseProg, Data.nil)
      else (comprDec G U lam d, encode (n, rest)) := rfl

/-- **The body of the decider**: run `prep`, then the universal machine on its output. -/
noncomputable def body (S' : Prog) : Prog := .let_ (prep G U UT S').code (callVar 0 U.univ)

theorem body_wellScoped (S' : Prog) : (body G U UT S').WellScoped 1 :=
  ⟨(prep G U UT S').closed, callVar_wellScoped (by decide) U.closed⟩

/-- The map whose fixed point is the decider: `d' ↦ hardcode body (encode (M, (λ, d')))`. -/
noncomputable def F (S' M : Prog) (lam : ℕ) : PolyTimeFun Prog Prog :=
  (PolyTimeFun.smn (Prog × (ℕ × Prog))).comp
    (PolyTimeFun.pair (PolyTimeFun.const (body G U UT S'))
      (PolyTimeFun.pair (PolyTimeFun.const M)
        (PolyTimeFun.pair (PolyTimeFun.const lam) (PolyTimeFun.id Prog))))

theorem F_apply (S' M : Prog) (lam : ℕ) (d : Prog) :
    F G U UT S' M lam d = hardcode (body G U UT S') (encode (M, (lam, d))) := rfl

/-- **The decider `𝒟^halt`** of the machine `M` at the parameter `λ`: the efficient Kleene fixed
point of `F`. -/
noncomputable def dec (S' M : Prog) (lam : ℕ) : Prog := kleeneFix U (F G U UT S' M lam)

/-- **The verifier `𝒱^halt`** of the machine `M` at the parameter `λ`. -/
noncomputable def Vhalt (S' M : Prog) (lam : ℕ) : Verifier 7 :=
  Verifier.ofSamplerDecider U (G.sampler lam) (dec G U UT S' M lam)

theorem Vhalt_eq_Vof (S' M : Prog) (lam : ℕ) :
    Vhalt G U UT S' M lam = Vof G U (descOf lam (dec G U UT S' M lam)) :=
  (Vof_descOf G U _ _).symm

@[simp] theorem Vhalt_sampler (S' M : Prog) (lam : ℕ) :
    (Vhalt G U UT S' M lam).sampler = G.sampler lam := rfl

theorem Vhalt_decider_prog (S' M : Prog) (lam : ℕ) :
    (Vhalt G U UT S' M lam).decider.prog =
      wrapCore U.univ (G.sampler lam).prog (encode (dec G U UT S' M lam)) := rfl

/-! ## Running the decider -/

/-- A run of `body` on `(P, (n, rest))` is a run of the program `prep` returns on the input it
returns. -/
theorem body_runs_iff (S' : Prog) (P : Prog × (ℕ × Prog)) (n : ℕ) (rest r : Data) :
    (∃ t, (body G U UT S').Runs (encode (P, (n, rest))) r t) ↔
      ∃ t, (prep G U UT S' (P, (n, rest))).1.Runs (prep G U UT S' (P, (n, rest))).2 r t := by
  obtain ⟨t₀, -, e₀⟩ := (prep G U UT S').computes (P, (n, rest))
  constructor
  · rintro ⟨t, h⟩
    change Eval [encode (P, (n, rest))] (.let_ _ _) r t at h
    cases h with
    | let_ h₁ h₂ =>
      obtain ⟨rfl, -⟩ := Eval.deterministic h₁ e₀
      obtain ⟨t', -, hU⟩ := callVar_runs_rev U.closed h₂
      rw [Env.get_cons_zero] at hU
      have hU' : U.univ.Runs (.cons (encode (prep G U UT S' (P, (n, rest))).1)
          (prep G U UT S' (P, (n, rest))).2) r t' := hU
      exact U.halts_of _ _ _ _ hU'
  · rintro ⟨t, h⟩
    obtain ⟨t', -, hU⟩ := U.time_le _ _ _ t h
    have hU' : Eval [encode (prep G U UT S' (P, (n, rest)))] U.univ r t' := hU
    have h₂ := callVar_eval
      (env := [encode (prep G U UT S' (P, (n, rest))), encode (P, (n, rest))]) (i := 0)
      U.closed (v := encode (prep G U UT S' (P, (n, rest)))) (by simp) hU'
    exact ⟨_, Eval.let_ e₀ h₂⟩

/-- A run of the decider on `v` is a run of `body` on its own description and `v`. -/
theorem dec_runs_iff (S' M : Prog) (lam : ℕ) (v r : Data) :
    (∃ t, (dec G U UT S' M lam).Runs v r t) ↔
      ∃ t, (body G U UT S').Runs (.cons (encode (M, (lam, dec G U UT S' M lam))) v) r t := by
  have hw := body_wellScoped G U UT S'
  unfold dec
  rw [kleeneFix_halts_iff]
  constructor
  · rintro ⟨t, h⟩
    have h' : (hardcode (body G U UT S')
        (encode (M, (lam, kleeneFix U (F G U UT S' M lam))))).Runs v r t := h
    obtain ⟨t', -, h''⟩ := hardcode_time_rev hw h'
    exact ⟨t', h''⟩
  · rintro ⟨t, h⟩
    exact ⟨_, hardcode_time hw h⟩

/-- **Acceptance of `𝒱^halt`** (blueprint `lem:dhalt-values`): the two questions have the
sampler's dimension, and then: everything is accepted if `M` halts within `Nat.size n`; nothing
is if the search halts within `Nat.size n`; otherwise exactly what the compressed decider of
`𝒱^halt` itself accepts. -/
theorem accepts_iff (S' M : Prog) (lam n : ℕ) (x y a b : BitStr) :
    (Vhalt G U UT S' M lam).decider.Accepts n x y a b ↔
      x.length = (G.sampler lam).dim n ∧ y.length = (G.sampler lam).dim n ∧
        (if (evalWithin M .nil (Nat.size n)).isSome then True
         else if (evalWithin (searchP S' lam (dec G U UT S' M lam)) .nil (Nat.size n)).isSome
           then False
         else (G.output ((Vhalt G U UT S' M lam).sampler.prog,
           (Vhalt G U UT S' M lam).decider.prog) lam).decider.Accepts n x y a b) := by
  rw [Vhalt, Verifier.ofSamplerDecider_accepts]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [dec_runs_iff,
    show Data.cons (encode (M, (lam, dec G U UT S' M lam))) (encode (n, x, y, a, b))
      = encode ((M, (lam, dec G U UT S' M lam)), (n, (encode (x, y, a, b) : Data))) from rfl,
    body_runs_iff, prep_apply]
  split_ifs with h1 h2
  · exact ⟨fun _ => trivial, fun _ => ⟨_, Eval.const _ _⟩⟩
  · refine ⟨fun ⟨t, h⟩ => ?_, fun h => h.elim⟩
    obtain ⟨he, -⟩ := Eval.deterministic h (Eval.const [Data.nil] (encode false))
    simp [encode_bool, Data.ofBool] at he
  · rw [Decider.Accepts, G.output_decider]
    show (∃ t, (comprDec G U lam (dec G U UT S' M lam)).Runs
      (encode (n, (encode (x, y, a, b) : Data))) (encode true) t) ↔ _
    rw [comprDec, G.samplerProg_eq]
    exact Iff.rfl

end MIPRE.Halting

end

/- MIPRE.Foundations.Halting.Paper.Size -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The halting verifier along the paper's route: sizes

The sizes of the descriptions the accounting of `Paper/Cost.lean` runs on, each an exact
affine function of `|M| + |λ|` — the binary encodings' sizes `esize M + esize lam` — with a
constant depending on `G`, `U`, `UT` and `S'` alone:

* the code of the map `F` (`esize_F_code`), which carries `body`, `M` and `λ` as constants;
* the two-argument program `kleeneProg` of the fixed point (`esize_kleeneProg_F`);
* the decider `dec M λ` itself, a hardcoding of `kleeneProg` to its own description
  (`esize_dec`), so **twice** the previous plus a constant — this is the `2|c|` of the
  criterion route and the reason the parameter `λ(M)` of `lem:lambda` is `Λ₀ + 4|M|`;
* `F` applied to the decider (`esize_F_dec`), the program the fixed point actually runs;
* the time bound of `F` (`F_timeBound_eval`) and the overhead of the fixed point's
  transfer (`kleeneOverhead_eq`).

The constants are what Lean computes from the constructors; they are named rather than
tracked, since only their existence matters downstream.
-/

namespace MIPRE.Halting

open Cost Cost.Prog Polynomial

variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)

/-- `esize n ≤ 4n + 1`: the binary numeral of `n` has at most `size n ≤ n` digits. -/
theorem esize_nat_le_self (n : ℕ) : esize n ≤ 4 * n + 1 :=
  (esize_nat_le n).trans (by have := Nat.size_le.2 (Nat.lt_two_pow_self (n := n)); omega)

/-- The size of the code of `F` beyond `|M| + |λ|`. -/
noncomputable def cF (S' : Prog) : ℕ := esize (body G U UT S') + esize smnProg + 77

theorem esize_F_code (S' M : Prog) (lam : ℕ) :
    esize (F G U UT S' M lam).code = esize M + esize lam + cF G U UT S' := by
  simp only [F, PolyTimeFun.comp, PolyTimeFun.pair, PolyTimeFun.const, PolyTimeFun.id,
    PolyTimeFun.smn, esize_eq_size_toData, toData, Data.size_cons, Data.size_ofNat]
  have h1 : M.toData.size = esize M := rfl
  have h1' : (encode M : Data).size = esize M := rfl
  have h2 : (encode lam : Data).size = esize lam := rfl
  have h3 : (body G U UT S').toData.size = esize (body G U UT S') := rfl
  have h3' : (encode (body G U UT S') : Data).size = esize (body G U UT S') := rfl
  have h4 : smnProg.toData.size = esize smnProg := rfl
  unfold cF
  omega

/-- The size of `kleeneProg U.univ F` beyond `|M| + |λ|`. -/
noncomputable def cK (S' : Prog) : ℕ := cF G U UT S' + esize U.univ + esize smnProg + 136

theorem esize_kleeneProg_F (S' M : Prog) (lam : ℕ) :
    esize (kleeneProg U.univ (F G U UT S' M lam)) = esize M + esize lam + cK G U UT S' := by
  have h0 := esize_F_code G U UT S' M lam
  simp only [kleeneProg, callVar, esize_eq_size_toData, toData, Data.size_cons,
    Data.size_ofNat, Data.size_nil] at h0 ⊢
  have h1 : U.univ.toData.size = esize U.univ := rfl
  have h2 : smnProg.toData.size = esize smnProg := rfl
  have h3 : M.toData.size = esize M := rfl
  unfold cK
  omega

/-- The size of the decider `dec M λ` beyond `2 (|M| + |λ|)`. -/
noncomputable def cD (S' : Prog) : ℕ := 2 * cK G U UT S' + 35

theorem esize_dec (S' M : Prog) (lam : ℕ) :
    esize (dec G U UT S' M lam) = 2 * (esize M + esize lam) + cD G U UT S' := by
  rw [dec, kleeneFix, hardcode_size]
  have h1 : (encode (kleeneProg U.univ (F G U UT S' M lam)) : Data).size =
    esize (kleeneProg U.univ (F G U UT S' M lam)) := rfl
  rw [h1, esize_kleeneProg_F, cD]
  omega

/-- The description `(M, (λ, e))` has size `|M| + |λ| + |e| + 2`. -/
theorem size_descData (M : Prog) (lam : ℕ) (e : Prog) :
    (encode (M, (lam, e)) : Data).size = esize M + esize lam + esize e + 2 := by
  show esize M + (esize lam + esize e + 1) + 1 = _
  omega

/-- `F e = hardcode body (M, (λ, e))` has size `|body| + |M| + |λ| + |e| + 37`. -/
theorem esize_F_apply (S' M : Prog) (lam : ℕ) (e : Prog) :
    esize (F G U UT S' M lam e) = esize (body G U UT S') + esize M + esize lam + esize e + 37 := by
  rw [F_apply, hardcode_size, size_descData]
  omega

/-- The time bound of `F`: affine in the argument and in `|body| + |M| + |λ|`. -/
theorem F_timeBound_eval (S' M : Prog) (lam x : ℕ) :
    (F G U UT S' M lam).timeBound.eval x =
      2 * (esize (body G U UT S') + esize M + esize lam + x) + 47 := by
  simp only [F, PolyTimeFun.comp, PolyTimeFun.pair, PolyTimeFun.const, PolyTimeFun.id,
    PolyTimeFun.smn, eval_add, eval_comp, eval_X, eval_C, eval_one]
  omega

/-- The overhead of the fixed point's time transfer beyond `21 (|M| + |λ|)`. -/
noncomputable def cO (S' : Prog) : ℕ :=
  7 * cK G U UT S' + 5 * cD G U UT S' + 4 * esize (body G U UT S') + 181

theorem kleeneOverhead_eq (S' M : Prog) (lam : ℕ) :
    kleeneOverhead U (F G U UT S' M lam) = 21 * (esize M + esize lam) + cO G U UT S' := by
  have h1 := esize_kleeneProg_F G U UT S' M lam
  have h2 := esize_dec G U UT S' M lam
  have h3 := esize_F_apply G U UT S' M lam (dec G U UT S' M lam)
  have h4 := F_timeBound_eval G U UT S' M lam (esize (dec G U UT S' M lam))
  rw [kleeneOverhead]
  change 7 * esize (kleeneProg U.univ (F G U UT S' M lam)) + esize (dec G U UT S' M lam) +
    (F G U UT S' M lam).timeBound.eval (esize (dec G U UT S' M lam)) +
    2 * esize (F G U UT S' M lam (dec G U UT S' M lam)) + 60 = _
  rw [h1, h4, h3, h2, cO]
  omega

end MIPRE.Halting

end

/- MIPRE.Foundations.Halting.Paper.Cost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The halting verifier along the paper's route: the accounting

Blueprint `lem:lambda` in the paper's form (`recursive.tex`), for the polynomial-time halting
reduction of `planning/polytime-halting.md`: the verifier `Vhalt M λ` is `λ`-bounded
(`Verifier.IsBounded λ`) as soon as `λ ≥ Λ₀ + 4|M|`, for a threshold `Λ₀` depending on the
compressor, the universal machines and the search program alone — and at such `λ` the
compressor's bound `poly(n, λ)` is below `n ^ λ` at every level `n ≥ 2`, which is what the
induction of `Paper/Induction.lean` runs on.

The accounting has three layers.

* **The decider's run** (`dec_cost`): on `(n, d)`, `dec M λ` runs within `decRunZ z |d|` at
  `z = n + |M| + λ`, an explicit expression assembled along the fixed point's time transfer
  (`Cost.kleeneFix_runs_of`), the hardcoding of the description (`hardcode_time`), the run of
  `prep` (its `timeBound`), the universal machine on what `prep` returns (`U.time_le`) and
  the compressed decider's own time (`GapCompression.decider_time`). `decRunZ` is a `PolyCost`,
  so the run is within `Q(n + |M| + λ) · (|d| + 1) ^ k` for a polynomial `Q` and a degree `k`
  depending on `G`, `U`, `UT`, `S'` alone (`decCostPoly`, `decCostDeg`, `dec_cost_spec`).
  This fine form, polynomial in the level with `|M|` and `λ` as parameters, is what the class
  verifier of the paper's `MIP*` needs at the fixed level `C`; `IsBounded` only records
  `n ^ λ`.
* **The wrapped decider** (`Vhalt_decider_cost`): `Prog.wrapCoreCost` of `Halting/WrapperCost`
  with the inner cost above, bounded by the master expression `WZ z` at the largest `z` of the
  index, `|M|`, `λ` and the input size (`wrapCoreCost_le_WZ`).
* **The clauses** of `IsBounded λ`, each absorbed past a threshold by `PolyBounded.absorb`
  (the dimension, the sampler's and the decider's times, and the parameter inequality
  `poly(n, λ) ≤ n ^ λ`) or `PolyBounded.absorb_log` (the size, where the decider's description
  is `2 (|M| + |λ|)` plus a constant, so that `λ ≥ Λ₀ + 4|M|` leaves room for it).

The threshold is existential (`exists_lamBound`, `Lam0`), as in `lem:lambda`: the paper's
`λ(M) = poly(|M|)` is here the affine `Λ₀ + 4|M|`, and the constant `Λ₀` is whatever the
absorption thresholds are.
-/

namespace MIPRE.Halting

open Cost Cost.Prog Cost.Prog.ProgD Polynomial

variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)

/-! ## What `prep` returns -/

/-- The cost of the two constant programs: the sizes of `encode true` and `encode false`. -/
def constCost : ℕ := (encode true : Data).size + (encode false : Data).size

/-- The size of the program `prep` returns, at the parameter `λ` and the inner decider `e`:
the compressed decider's, from `compress`'s time bound at the size of its input. -/
noncomputable def progSize (lam : ℕ) (e : Prog) : ℕ :=
  G.compress.timeBound.eval (2 * G.samplerProg.timeBound.eval (esize lam) + esize e +
    2 * esize U.univ + wrapNodes + esize lam + 2) + esize trueProg + esize falseProg

/-- The description `wrapCore univ s (encode e)` has size `|s| + |e| + 2|univ| + wrapNodes`. -/
theorem esize_wrapCore (s e : Prog) :
    esize (wrapCore U.univ s (encode e)) = esize s + esize e + 2 * esize U.univ + wrapNodes := by
  show (encode (wrapCore U.univ s (encode e)) : Data).size = _
  rw [← dWrapCore_eq, size_dWrapCore]
  rfl

/-- **What `prep` returns, on the description `(M, (λ, e))` and the input `(n, d)`**: a program
of size at most `progSize λ e`, an input of size at most `|n| + |d| + 1`, and the program runs
on the input within the compressed decider's time plus a constant. -/
theorem prep_output (S' M : Prog) (lam : ℕ) (e : Prog) (n : ℕ) (d : Data) :
    esize (prep G U UT S' ((M, (lam, e)), (n, d))).1 ≤ progSize G U lam e ∧
    (prep G U UT S' ((M, (lam, e)), (n, d))).2.size ≤ esize n + d.size + 1 ∧
    ∃ r t, t ≤ G.bound.eval (n + lam) * (d.size + 1) ^ G.deg + constCost ∧
      (prep G U UT S' ((M, (lam, e)), (n, d))).1.Runs
        (prep G U UT S' ((M, (lam, e)), (n, d))).2 r t := by
  rw [prep_apply]
  split_ifs with h1 h2
  · refine ⟨?_, ?_, encode true, _, ?_, Eval.const _ _⟩
    · simp only [progSize]; omega
    · simp only [Data.size_nil]; omega
    · simp only [constCost]; omega
  · refine ⟨?_, ?_, encode false, _, ?_, Eval.const _ _⟩
    · simp only [progSize]; omega
    · simp only [Data.size_nil]; omega
    · simp only [constCost]; omega
  · refine ⟨?_, ?_, ?_⟩
    · show esize (comprDec G U lam e) ≤ _
      unfold comprDec progSize
      refine le_trans ((G.compress.esize_apply_le _).trans (polynomial_eval_mono _ ?_))
        (Nat.le_add_right _ _) |>.trans (Nat.le_add_right _ _)
      simp only [esize_prod]
      have h1 : esize (G.samplerProg lam) ≤ G.samplerProg.timeBound.eval (esize lam) :=
        G.samplerProg.esize_apply_le lam
      have h2 := esize_wrapCore U (G.samplerProg lam) e
      omega
    · show (Data.cons (encode n) d).size ≤ _
      simp only [Data.size_cons]
      exact le_rfl
    · obtain ⟨r, t, ht, h⟩ := G.decider_time
        (G.samplerProg lam, wrapCore U.univ (G.samplerProg lam) (encode e)) lam n d
      rw [G.output_decider] at h
      exact ⟨r, t, by omega, h⟩

/-! ## The decider's run

Every atom of the cost — `|n|`, `|M| + |λ|`, `|λ|`, `n`, `λ` — is at most `4z + 1` or `z` at
`z = n + |M| + λ`; `muZ` is the common bound on the encodings' sizes. -/

/-- The common bound `5z + 1` on `|n|`, `|M| + |λ|` and `|λ|`. -/
def muZ (z : ℕ) : ℕ := 5 * z + 1

/-- The size of the decider, in `z`. -/
noncomputable def eZ (S' : Prog) (z : ℕ) : ℕ := 2 * muZ z + cD G U UT S'

/-- The size of the description `(M, (λ, dec M λ))`, in `z`. -/
noncomputable def pZ (S' : Prog) (z : ℕ) : ℕ := 3 * muZ z + cD G U UT S' + 2

/-- The size of `F (dec M λ)`, in `z`. -/
noncomputable def feZ (S' : Prog) (z : ℕ) : ℕ := esize (body G U UT S') + pZ G U UT S' z + 35

/-- The size of the input `(n, d)`, in `z` and `|d|`. -/
def vZ (z s : ℕ) : ℕ := muZ z + s + 1

/-- The time of `prep`, in `z` and `|d|`. -/
noncomputable def tpZ (S' : Prog) (z s : ℕ) : ℕ :=
  (prep G U UT S').timeBound.eval (pZ G U UT S' z + vZ z s + 1)

/-- The size of the program `prep` returns, in `z`. -/
noncomputable def sigmaZ (S' : Prog) (z : ℕ) : ℕ :=
  G.compress.timeBound.eval (2 * G.samplerProg.timeBound.eval (muZ z) + eZ G U UT S' z +
    2 * esize U.univ + wrapNodes + muZ z + 2) + esize trueProg + esize falseProg

/-- The time of the program `prep` returns, in `z` and `|d|`. -/
noncomputable def tcZ (z s : ℕ) : ℕ := G.bound.eval (2 * z) * (s + 1) ^ G.deg + constCost

/-- The time of the universal machine on it, in `z` and `|d|`. -/
noncomputable def tuZ (S' : Prog) (z s : ℕ) : ℕ :=
  U.bound.eval (sigmaZ G U UT S' z + vZ z s + tcZ G z s)

/-- The time of `body`, in `z` and `|d|`. -/
noncomputable def tbZ (S' : Prog) (z s : ℕ) : ℕ :=
  tpZ G U UT S' z s + (sigmaZ G U UT S' z + vZ z s + 1 + 1 + tuZ G U UT S' z s + 1) + 1

/-- The time of `F (dec M λ)`, in `z` and `|d|`. -/
noncomputable def tfZ (S' : Prog) (z s : ℕ) : ℕ :=
  tbZ G U UT S' z s + pZ G U UT S' z + vZ z s + 3

/-- The overhead of the fixed point's transfer, in `z`. -/
noncomputable def ovZ (S' : Prog) (z : ℕ) : ℕ := 21 * muZ z + cO G U UT S'

/-- **The master bound on the decider's run**, in `z` and `|d|`. -/
noncomputable def decRunZ (S' : Prog) (z s : ℕ) : ℕ :=
  U.bound.eval (vZ z s + tfZ G U UT S' z s + feZ G U UT S' z) + 3 * vZ z s + ovZ G U UT S' z

/-- **The decider's run**: on `(n, d)`, `dec M λ` halts within `decRunZ (n + |M| + λ) |d|`. -/
theorem dec_cost (S' M : Prog) (lam n : ℕ) (d : Data) :
    ∃ r t, t ≤ decRunZ G U UT S' (n + esize M + lam) d.size ∧
      (dec G U UT S' M lam).Runs (.cons (encode n) d) r t := by
  set z := n + esize M + lam with hz
  set e := dec G U UT S' M lam with he
  -- the atoms
  have hμ : esize M + esize lam ≤ muZ z := by
    have := esize_nat_le_self lam; unfold muZ; omega
  have hn : esize n ≤ muZ z := by
    have := esize_nat_le_self n; unfold muZ; omega
  have hl : esize lam ≤ muZ z := by
    have := esize_nat_le_self lam; unfold muZ; omega
  have he_sz' : esize e ≤ 2 * muZ z + cD G U UT S' := by
    rw [he, esize_dec]; omega
  have he_sz : esize e ≤ eZ G U UT S' z := he_sz'
  have hP_sz : (encode (M, (lam, e)) : Data).size ≤ pZ G U UT S' z := by
    rw [size_descData]; unfold pZ; omega
  have hv_sz : (Data.cons (encode n) d).size = esize n + d.size + 1 := rfl
  have hv_le : (Data.cons (encode n) d).size ≤ vZ z d.size := by
    rw [hv_sz]; unfold vZ; omega
  have hFe : esize (F G U UT S' M lam e) ≤ feZ G U UT S' z := by
    rw [esize_F_apply]; unfold feZ pZ; omega
  have hov : kleeneOverhead U (F G U UT S' M lam) ≤ ovZ G U UT S' z := by
    rw [kleeneOverhead_eq]; unfold ovZ; omega
  -- the run of `prep`
  set q := prep G U UT S' ((M, (lam, e)), (n, d)) with hq
  obtain ⟨tp, htp, hp⟩ := (prep G U UT S').computes ((M, (lam, e)), (n, d))
  have htp' : tp ≤ tpZ G U UT S' z d.size := by
    refine htp.trans (polynomial_eval_mono _ ?_)
    have h1 : esize ((M, (lam, e)), (n, d)) =
        (encode (M, (lam, e)) : Data).size + (esize n + d.size + 1) + 1 := rfl
    rw [h1]; unfold vZ; omega
  obtain ⟨hc_sz, hw_sz, r, tc, htc, hc⟩ := prep_output G U UT S' M lam e n d
  have hσ : esize q.1 ≤ sigmaZ G U UT S' z := by
    refine hc_sz.trans ?_
    unfold progSize sigmaZ
    have h1 := polynomial_eval_mono G.samplerProg.timeBound hl
    refine Nat.add_le_add_right (Nat.add_le_add_right (polynomial_eval_mono _ ?_) _) _
    omega
  have hw : q.2.size ≤ vZ z d.size := hw_sz.trans (by unfold vZ; omega)
  have htc' : tc ≤ tcZ G z d.size := by
    refine htc.trans ?_
    unfold tcZ
    have := polynomial_eval_mono G.bound (show n + lam ≤ 2 * z by omega)
    have := Nat.mul_le_mul_right ((d.size + 1) ^ G.deg) this
    omega
  -- the universal machine on it
  obtain ⟨tu, htu, hu⟩ := U.time_le q.1 q.2 r tc hc
  have htu' : tu ≤ tuZ G U UT S' z d.size := by
    refine htu.trans (polynomial_eval_mono _ ?_)
    omega
  -- the run of `body`
  have hq_sz : esize q = esize q.1 + q.2.size + 1 := rfl
  have hbody : (body G U UT S').Runs (.cons (encode (M, (lam, e))) (.cons (encode n) d)) r
      (tp + (esize q + 1 + tu + 1) + 1) := by
    have hu' : Eval [encode q] U.univ r tu := hu
    have h₂ := callVar_eval (env := [encode q, encode ((M, (lam, e)), (n, d))]) (i := 0)
      U.closed (v := encode q) (by simp) hu'
    exact Eval.let_ hp h₂
  have hF : (F G U UT S' M lam e).Runs (.cons (encode n) d) r
      (tp + (esize q + 1 + tu + 1) + 1 + (encode (M, (lam, e)) : Data).size +
        (Data.cons (encode n) d).size + 3) :=
    hardcode_time (body_wellScoped G U UT S') hbody
  -- the fixed point
  have hF' : (F G U UT S' M lam (kleeneFix U (F G U UT S' M lam))).Runs
      (.cons (encode n) d) r _ := hF
  obtain ⟨t', ht', hrun⟩ := kleeneFix_runs_of U (F G U UT S' M lam) hF'
  have ht'' : t' ≤ U.bound.eval ((Data.cons (encode n) d).size +
      (tp + (esize q + 1 + tu + 1) + 1 + (encode (M, (lam, e)) : Data).size +
        (Data.cons (encode n) d).size + 3) + esize (F G U UT S' M lam e)) +
      3 * (Data.cons (encode n) d).size + kleeneOverhead U (F G U UT S' M lam) := ht'
  refine ⟨r, t', ht''.trans ?_, hrun⟩
  have htf : tp + (esize q + 1 + tu + 1) + 1 + (encode (M, (lam, e)) : Data).size +
      (Data.cons (encode n) d).size + 3 ≤ tfZ G U UT S' z d.size := by
    unfold tfZ tbZ; omega
  have hev := polynomial_eval_mono U.bound (Nat.add_le_add (Nat.add_le_add hv_le htf) hFe)
  unfold decRunZ
  omega

/-! ## The polynomial form -/

/-- `(|d| + 1) ^ k` is a polynomial cost. -/
theorem polyCost_pow_size (k : ℕ) : PolyCost fun (_ : ℕ) (d : Data) => (d.size + 1) ^ k :=
  ⟨fun _ => 1, k, PolyBounded.const 1, fun _ d => by simp⟩

theorem polyBounded_muZ : PolyBounded muZ := (PolyBounded.id.const_mul 5).add_const 1

theorem polyBounded_eZ (S' : Prog) : PolyBounded (eZ G U UT S') :=
  (polyBounded_muZ.const_mul 2).add_const _

theorem polyBounded_pZ (S' : Prog) : PolyBounded (pZ G U UT S') :=
  ((polyBounded_muZ.const_mul 3).add_const _).add_const 2

theorem polyBounded_feZ (S' : Prog) : PolyBounded (feZ G U UT S') :=
  ((PolyBounded.const _).add (polyBounded_pZ G U UT S')).add_const 35

theorem polyBounded_sigmaZ (S' : Prog) : PolyBounded (sigmaZ G U UT S') :=
  ((PolyBounded.eval _ ((((((PolyBounded.eval _ polyBounded_muZ).const_mul 2).add
    (polyBounded_eZ G U UT S')).add_const _).add_const _).add polyBounded_muZ
    |>.add_const 2)).add_const _).add_const _

theorem polyBounded_ovZ (S' : Prog) : PolyBounded (ovZ G U UT S') :=
  (polyBounded_muZ.const_mul 21).add_const _

theorem polyCost_vZ : PolyCost fun z d => vZ z d.size :=
  ((PolyCost.ofIndex polyBounded_muZ).add PolyCost.size).add (PolyCost.const 1)

theorem polyCost_tpZ (S' : Prog) : PolyCost fun z d => tpZ G U UT S' z d.size :=
  PolyCost.poly _ (((PolyCost.ofIndex (polyBounded_pZ G U UT S')).add polyCost_vZ).add
    (PolyCost.const 1))

theorem polyCost_tcZ : PolyCost fun z d => tcZ G z d.size :=
  ((PolyCost.ofIndex (PolyBounded.eval _ (PolyBounded.id.const_mul 2))).mul
    (polyCost_pow_size G.deg)).add (PolyCost.const _)

theorem polyCost_tuZ (S' : Prog) : PolyCost fun z d => tuZ G U UT S' z d.size :=
  PolyCost.poly _ (((PolyCost.ofIndex (polyBounded_sigmaZ G U UT S')).add polyCost_vZ).add
    (polyCost_tcZ G))

theorem polyCost_tbZ (S' : Prog) : PolyCost fun z d => tbZ G U UT S' z d.size :=
  ((polyCost_tpZ G U UT S').add (((((PolyCost.ofIndex (polyBounded_sigmaZ G U UT S')).add
    polyCost_vZ).add (PolyCost.const 1)).add (PolyCost.const 1)).add
    (polyCost_tuZ G U UT S') |>.add (PolyCost.const 1))).add (PolyCost.const 1)

theorem polyCost_tfZ (S' : Prog) : PolyCost fun z d => tfZ G U UT S' z d.size :=
  (((polyCost_tbZ G U UT S').add (PolyCost.ofIndex (polyBounded_pZ G U UT S'))).add
    polyCost_vZ).add (PolyCost.const 3)

theorem polyCost_decRunZ (S' : Prog) : PolyCost fun z d => decRunZ G U UT S' z d.size :=
  ((PolyCost.poly _ ((polyCost_vZ.add (polyCost_tfZ G U UT S')).add
    (PolyCost.ofIndex (polyBounded_feZ G U UT S')))).add
    ((PolyCost.const 3).mul polyCost_vZ)).add (PolyCost.ofIndex (polyBounded_ovZ G U UT S'))

/-- **The decider's cost, in polynomial form**: a polynomial `Q` and a degree `k`, depending on
`G`, `U`, `UT` and `S'` alone, with `dec M λ` halting on `(n, d)` within
`Q (n + |M| + λ) · (|d| + 1) ^ k`. -/
theorem exists_dec_cost_poly (S' : Prog) : ∃ (Q : Polynomial ℕ) (k : ℕ),
    ∀ (M : Prog) (lam n : ℕ) (d : Data), ∃ r t,
      t ≤ Q.eval (n + esize M + lam) * (d.size + 1) ^ k ∧
        (dec G U UT S' M lam).Runs (.cons (encode n) d) r t := by
  obtain ⟨Cq, k, hCq, hb⟩ := polyCost_decRunZ G U UT S'
  refine ⟨hCq.poly, k, fun M lam n d => ?_⟩
  obtain ⟨r, t, ht, h⟩ := dec_cost G U UT S' M lam n d
  exact ⟨r, t, ht.trans ((hb _ d).trans (Nat.mul_le_mul_right _ (hCq.le_poly_eval _))), h⟩

/-- The polynomial of the decider's cost. -/
noncomputable def decCostPoly (S' : Prog) : Polynomial ℕ :=
  (exists_dec_cost_poly G U UT S').choose

/-- The degree of the decider's cost in the input size. -/
noncomputable def decCostDeg (S' : Prog) : ℕ :=
  (exists_dec_cost_poly G U UT S').choose_spec.choose

theorem dec_cost_spec (S' M : Prog) (lam n : ℕ) (d : Data) : ∃ r t,
    t ≤ (decCostPoly G U UT S').eval (n + esize M + lam) * (d.size + 1) ^ decCostDeg G U UT S' ∧
      (dec G U UT S' M lam).Runs (.cons (encode n) d) r t :=
  (exists_dec_cost_poly G U UT S').choose_spec.choose_spec M lam n d

/-! ## The wrapped decider -/

/-- **The decider of `𝒱^halt`, on every input**: the wrapper's cost with the inner cost in
polynomial form. -/
theorem Vhalt_decider_cost (S' M : Prog) (lam n : ℕ) (d : Data) :
    ∃ r t, t ≤ wrapCoreCost U (G.sampler lam) (dec G U UT S' M lam)
        (fun m => G.bound.eval (m + lam)) G.deg n
        ((decCostPoly G U UT S').eval (n + esize M + lam) * (d.size + 1) ^ decCostDeg G U UT S')
        d.size ∧
      (Vhalt G U UT S' M lam).decider.prog.Runs (.cons (encode n) d) r t :=
  wrapCore_cost' U (G.sampler lam) (dec G U UT S' M lam) _ G.deg
    (fun m d => G.sampler_time lam m d) n
    (fun s => (decCostPoly G U UT S').eval (n + esize M + lam) * (s + 1) ^ decCostDeg G U UT S')
    (fun d => dec_cost_spec G U UT S' M lam n d) d

/-- The compressed sampler's program at `λ` has size at most `samplerProg`'s time bound at
`|λ|`. -/
theorem esize_sampler_prog_le (lam : ℕ) :
    esize (G.sampler lam).prog ≤ G.samplerProg.timeBound.eval (esize lam) := by
  rw [← G.samplerProg_eq]
  exact G.samplerProg.esize_apply_le lam

/-- The size of the compressed sampler's program, in `z`. -/
noncomputable def sampSizeZ (z : ℕ) : ℕ := G.samplerProg.timeBound.eval (muZ z)

/-- The compressor's bound `poly(m, λ)`, in `z`. -/
noncomputable def betaZ (z : ℕ) : ℕ := G.bound.eval (2 * z)

/-- `wrapHeadZ`, in `z`. -/
noncomputable def headWZ (z : ℕ) : ℕ :=
  sampSizeZ G z + muZ z + (encode CL.Sampler.Query.dimension : Data).size + (4 * betaZ G z + 1) +
    betaZ G z * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ G.deg +
    U.bound.eval (sampSizeZ G z + (muZ z + (encode CL.Sampler.Query.dimension : Data).size + 1) +
      betaZ G z * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ G.deg) +
    (betaZ G z + 2) * ((betaZ G z + 1) * (4 * betaZ G z + 14) + 7 * (4 * betaZ G z + 1) +
      8 * betaZ G z + 90) + 10

/-- **The master bound on the wrapped decider's cost**, in `z`: `wrapCoreCost` with every atom
replaced by its bound. -/
noncomputable def WZ (S' : Prog) (z : ℕ) : ℕ :=
  (60 * headWZ G U z ^ 2 + 4) + 2 * (60 * (z + betaZ G z + 30) ^ 2) +
    (2 * (eZ G U UT S' z + muZ z + z + 2) +
      U.bound.eval (eZ G U UT S' z + (muZ z + z + 1) +
        (decCostPoly G U UT S').eval (3 * z) * (z + 1) ^ decCostDeg G U UT S')) + 20

theorem polyBounded_sampSizeZ : PolyBounded (sampSizeZ G) := PolyBounded.eval _ polyBounded_muZ

theorem polyBounded_betaZ : PolyBounded (betaZ G) :=
  PolyBounded.eval _ (PolyBounded.id.const_mul 2)

theorem polyBounded_headWZ : PolyBounded (headWZ G U) := by
  have hσ := polyBounded_sampSizeZ G
  have hβ := polyBounded_betaZ G
  have hμ := polyBounded_muZ
  unfold headWZ
  exact (((((((hσ.add hμ).add (PolyBounded.const _)).add ((hβ.const_mul 4).add_const 1)).add
    (hβ.mul (PolyBounded.const _))).add
    (PolyBounded.eval _ ((hσ.add ((hμ.add_const _).add_const 1)).add
      (hβ.mul (PolyBounded.const _))))).add
    ((hβ.add_const 2).mul ((((hβ.add_const 1).mul ((hβ.const_mul 4).add_const 14)).add
      (((hβ.const_mul 4).add_const 1).const_mul 7)).add
      ((hβ.const_mul 8).add_const 90)))).add_const 10)

theorem polyBounded_WZ (S' : Prog) : PolyBounded (WZ G U UT S') := by
  have hz := PolyBounded.id
  have hμ := polyBounded_muZ
  have he := polyBounded_eZ G U UT S'
  unfold WZ
  exact ((((((polyBounded_headWZ G U).pow 2).const_mul 60).add_const 4).add
    (((((hz.add (polyBounded_betaZ G)).add_const 30).pow 2).const_mul 60).const_mul 2)).add
    (((((he.add hμ).add hz).add_const 2).const_mul 2).add
      (PolyBounded.eval _ (((he.add ((hμ.add hz).add_const 1)).add
        ((PolyBounded.eval _ (hz.const_mul 3)).mul ((hz.add_const 1).pow _))))))).add_const 20

attribute [local gcongr] polynomial_eval_mono Nat.size_le_size

/-- **The wrapped decider's cost is below the master bound** at any `z` above the index, `|M|`,
`λ` and the input size. -/
theorem wrapCoreCost_le_WZ (S' M : Prog) {lam m s z : ℕ} (hM : esize M ≤ z) (hm : m ≤ z)
    (hl : lam ≤ z) (hs : s ≤ z) :
    wrapCoreCost U (G.sampler lam) (dec G U UT S' M lam) (fun m => G.bound.eval (m + lam)) G.deg
        m ((decCostPoly G U UT S').eval (m + esize M + lam) * (s + 1) ^ decCostDeg G U UT S') s ≤
      WZ G U UT S' z := by
  have hμ : esize M + esize lam ≤ muZ z := by
    have := esize_nat_le_self lam; unfold muZ; omega
  have hem : esize m ≤ muZ z := by
    have := esize_nat_le_self m; unfold muZ; omega
  have hel : esize lam ≤ muZ z := by
    have := esize_nat_le_self lam; unfold muZ; omega
  have hσ : esize (G.sampler lam).prog ≤ sampSizeZ G z :=
    (esize_sampler_prog_le G lam).trans (polynomial_eval_mono _ hel)
  have hβ : G.bound.eval (m + lam) ≤ betaZ G z := polynomial_eval_mono _ (by omega)
  have hdim : (G.sampler lam).dim m ≤ betaZ G z := (G.sampler_dim _ m).trans hβ
  have hedim : esize ((G.sampler lam).dim m) ≤ 4 * betaZ G z + 1 :=
    (esize_nat_le_self _).trans (by omega)
  have hsdim : Nat.size ((G.sampler lam).dim m) ≤ betaZ G z :=
    (Nat.size_le.2 Nat.lt_two_pow_self).trans hdim
  have he : esize (dec G U UT S' M lam) ≤ eZ G U UT S' z := by
    rw [esize_dec]; unfold eZ; omega
  have hQ : (decCostPoly G U UT S').eval (m + esize M + lam) * (s + 1) ^ decCostDeg G U UT S' ≤
      (decCostPoly G U UT S').eval (3 * z) * (z + 1) ^ decCostDeg G U UT S' :=
    Nat.mul_le_mul (polynomial_eval_mono _ (by omega)) (Nat.pow_le_pow_left (by omega) _)
  have hcheck : checkCost s ((G.sampler lam).dim m) ≤ 60 * (z + betaZ G z + 30) ^ 2 := by
    unfold checkCost; gcongr
  have hhead : wrapHeadZ U (G.sampler lam) (fun m => G.bound.eval (m + lam)) G.deg m ≤
      headWZ G U z := by
    unfold wrapHeadZ headWZ; gcongr
  unfold wrapCoreCost WZ
  gcongr

/-! ## The clauses of `IsBounded` -/

/-- **The sampler clauses and the parameter inequality**: past a threshold on `λ`, at every
index `m ≥ 2` the compressor's bound `poly(m, λ)` is below `m ^ λ`, so the compressed sampler
at `λ` has dimension at most `m ^ λ` and runs within `m ^ λ · (|d| + 1) ^ λ`. -/
theorem sampler_clauses_paper : ∃ n₀, ∀ lam, n₀ ≤ lam → ∀ m, 2 ≤ m →
    G.bound.eval (m + lam) ≤ m ^ lam ∧ (G.sampler lam).dim m ≤ m ^ lam ∧
      (G.sampler lam).TimeBoundAt m (m ^ lam) lam := by
  obtain ⟨n₀, hn₀⟩ := (PolyBounded.eval G.bound PolyBounded.id).absorb
  refine ⟨max n₀ G.deg, fun lam hl m hm => ?_⟩
  have h1 : G.bound.eval (m + lam) ≤ m ^ lam := by
    have := hn₀ lam (le_trans (le_max_left _ _) hl) m hm 1 le_rfl
    rw [one_pow, mul_one, mul_one] at this
    exact (polynomial_eval_mono _ (by omega)).trans this
  exact ⟨h1, (G.sampler_dim _ m).trans h1,
    (G.sampler_time lam m).mono h1 (le_trans (le_max_right _ _) hl)⟩

/-- **The decider clause**: past a threshold on `λ`, for `|M| ≤ λ`, the decider of `𝒱^halt`
runs within `m ^ λ · (|d| + 1) ^ λ` at every index `m ≥ 2`. -/
theorem decider_clause_paper (S' : Prog) : ∃ n₀, ∀ (M : Prog) (lam : ℕ), n₀ ≤ lam →
    esize M ≤ lam → ∀ m, 2 ≤ m →
    (Vhalt G U UT S' M lam).decider.TimeBoundAt m (m ^ lam) lam := by
  obtain ⟨n₀, hn₀⟩ := (polyBounded_WZ G U UT S').absorb
  refine ⟨n₀, fun M lam hl hM m hm d => ?_⟩
  obtain ⟨r, t, ht, hrun⟩ := Vhalt_decider_cost G U UT S' M lam m d
  refine ⟨r, t, ht.trans ?_, hrun⟩
  have hz := hn₀ lam hl m hm (d.size + 1) (by omega)
  refine le_trans (wrapCoreCost_le_WZ G U UT S' M ?_ ?_ ?_ ?_) hz
  · nlinarith
  · nlinarith
  · nlinarith
  · nlinarith

/-- The size of `𝒱^halt` beyond `2|M|`, as a function of `|λ|`. -/
noncomputable def vsizeZ (S' : Prog) (l : ℕ) : ℕ :=
  G.samplerProg.timeBound.eval l + 2 * l + (cD G U UT S' + 2 * esize U.univ + wrapNodes)

theorem polyBounded_vsizeZ (S' : Prog) : PolyBounded (vsizeZ G U UT S') :=
  ((PolyBounded.eval _ PolyBounded.id).add (PolyBounded.id.const_mul 2)).add_const _

/-- The size of `𝒱^halt M λ` is at most `2|M| + vsizeZ |λ|`. -/
theorem Vhalt_size_le (S' M : Prog) (lam : ℕ) :
    (Vhalt G U UT S' M lam).size ≤ 2 * esize M + vsizeZ G U UT S' (esize lam) := by
  have h1 := esize_sampler_prog_le G lam
  have h2 : esize (Vhalt G U UT S' M lam).decider.prog =
      esize (G.sampler lam).prog + esize (dec G U UT S' M lam) + 2 * esize U.univ + wrapNodes := by
    rw [Vhalt_decider_prog, esize_wrapCore]
  have h3 := esize_dec G U UT S' M lam
  rw [Verifier.size]
  refine max_le ?_ ?_
  · show esize (G.sampler lam).prog ≤ _
    unfold vsizeZ; omega
  · show esize (Vhalt G U UT S' M lam).decider.prog ≤ _
    rw [h2, h3]; unfold vsizeZ; omega

/-- **The size clause**: past a threshold on `λ`, for `4|M| ≤ λ`, `|𝒱^halt M λ| ≤ λ`. -/
theorem size_clause_paper (S' : Prog) : ∃ n₀, ∀ (M : Prog) (lam : ℕ), n₀ ≤ lam →
    4 * esize M ≤ lam → (Vhalt G U UT S' M lam).size ≤ lam := by
  obtain ⟨n₀, hn₀⟩ := (polyBounded_vsizeZ G U UT S').absorb_log 1 4
  refine ⟨n₀, fun M lam hl hM => ?_⟩
  have h := hn₀ lam hl
  have h1 : vsizeZ G U UT S' (esize lam) ≤ vsizeZ G U UT S' (1 + 4 * Nat.size lam) := by
    have := esize_nat_le lam
    unfold vsizeZ
    have := polynomial_eval_mono G.samplerProg.timeBound
      (show esize lam ≤ 1 + 4 * Nat.size lam by omega)
    omega
  have h2 := Vhalt_size_le G U UT S' M lam
  omega

/-! ## `lem:lambda` -/

/-- **`lem:lambda`, the paper's form**: there is a threshold `Λ₀`, depending on `G`, `U`, `UT`
and `S'` alone, such that for every machine `M` and every `λ ≥ Λ₀ + 4|M|`, the verifier
`𝒱^halt M λ` is `λ`-bounded and the compressor's bound `poly(n, λ)` is below `n ^ λ` at every
level `n ≥ 2`. -/
theorem exists_lamBound (S' : Prog) : ∃ Λ₀ : ℕ, ∀ (M : Prog) (lam : ℕ),
    Λ₀ + 4 * esize M ≤ lam →
      (Vhalt G U UT S' M lam).IsBounded lam ∧
        ∀ n, 2 ≤ n → G.bound.eval (n + lam) ≤ n ^ lam := by
  obtain ⟨nS, hS⟩ := sampler_clauses_paper G
  obtain ⟨nD, hD⟩ := decider_clause_paper G U UT S'
  obtain ⟨nZ, hZ⟩ := size_clause_paper G U UT S'
  refine ⟨max nS (max nD nZ), fun M lam hl => ⟨⟨fun m hm => ?_, ?_⟩, fun n hn => ?_⟩⟩
  · obtain ⟨-, h1, h2⟩ := hS lam (by omega) m hm
    exact ⟨h1, h2, hD M lam (by omega) (by omega) m hm⟩
  · exact hZ M lam (by omega) (by omega)
  · exact (hS lam (by omega) n hn).1

/-- The threshold of `lem:lambda`. -/
noncomputable def Lam0 (S' : Prog) : ℕ := (exists_lamBound G U UT S').choose

theorem Lam0_spec (S' M : Prog) (lam : ℕ) (h : Lam0 G U UT S' + 4 * esize M ≤ lam) :
    (Vhalt G U UT S' M lam).IsBounded lam ∧
      ∀ n, 2 ≤ n → G.bound.eval (n + lam) ≤ n ^ lam :=
  (exists_lamBound G U UT S').choose_spec M lam h

end MIPRE.Halting

end

/- MIPRE.Foundations.Halting.Paper.Induction -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The halting verifier along the paper's route: the values at level `C`

Blueprint `thm:halting` in the paper's form, at a fixed level, from the decider of
`Paper/Decider.lean` and gap-preserving compression: for a machine `M` and a parameter `λ`
such that `𝒱^halt_{M,λ}` is `λ`-bounded (the accounting of `Paper/Cost.lean` supplies one),

* if `M` halts on the empty input, `𝒱^halt` has a value-`1` PCC strategy at level `C`;
* if it does not, `val*(𝒱^halt_C) ≤ 1/2`;

with `C = max C₀ 2` and answers of length at most `G.bound (C + λ)`.

The argument is the criterion's (`Cost.compressibility_criterion_levels`) at the fixed level
`C`, along the levels `C, 2 ^ C, 2 ^ (2 ^ C), …` of the recursion (`lv`): the two classes are
`A n`, a value-`1` PCC strategy at level `n` with answers of length at most `n ^ λ`, and `B n`,
value at most `1/2` there; `GapCompression.completeness` and `soundness` carry `A (2 ^ n) → A n`
and `B (2 ^ n) → B n` at every level where neither of the decider's first two branches fires
(`lem:dhalt-values`, the acceptance agreement with the compressed verifier); branch 1 puts a
level in `A` outright and branch 2 in `B`; and the search halts exactly when the start level
has value above `1/2` (`exists_semL`, `tabL_value`), which is what rules the search out below
the level where `M` halts, and rules the start level out of `B`'s complement when `M` does not.
-/

namespace MIPRE.Halting

open Cost Cost.Prog

variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)

/-- The level the reduction outputs: `max C₀ 2`, so that the time clauses of `IsBounded` apply
there. -/
def C (G : GapCompression) : ℕ := max G.C₀ 2

theorem two_le_C : 2 ≤ C G := le_max_right _ _

theorem C₀_le_C : G.C₀ ≤ C G := le_max_left _ _

/-- The levels of the recursion started at `C`: `C, 2 ^ C, 2 ^ (2 ^ C), …`. -/
def lv (G : GapCompression) : ℕ → ℕ
  | 0 => C G
  | j + 1 => 2 ^ lv G j

@[simp] theorem lv_zero : lv G 0 = C G := rfl

@[simp] theorem lv_succ (j : ℕ) : lv G (j + 1) = 2 ^ lv G j := rfl

theorem two_pow_le_lv : ∀ j, 2 ^ j ≤ lv G j
  | 0 => (Nat.pow_le_pow_right two_pos (Nat.zero_le 1)).trans (two_le_C G)
  | j + 1 => by
    rw [lv_succ, pow_succ]
    have h := two_pow_le_lv j
    have h2 : 2 ^ j * 2 ≤ 2 ^ 2 ^ j := by
      rw [← pow_succ]
      exact Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self)
    exact h2.trans (Nat.pow_le_pow_right two_pos h)

theorem C_le_lv : ∀ j, C G ≤ lv G j
  | 0 => le_rfl
  | j + 1 => by
    rw [lv_succ]
    exact (C_le_lv j).trans Nat.lt_two_pow_self.le

theorem lv_mono {j k : ℕ} (h : j ≤ k) : lv G j ≤ lv G k := by
  induction k with
  | zero => rw [Nat.le_zero.1 h]
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with hlt | hge
    · exact (ih (Nat.lt_succ_iff.1 hlt)).trans (by rw [lv_succ]; exact Nat.lt_two_pow_self.le)
    · rw [Nat.le_antisymm h hge]

theorem exists_le_size_lv (k : ℕ) : ∃ j, k ≤ Nat.size (lv G j) := by
  refine ⟨k, ?_⟩
  have h := Nat.size_le_size (two_pow_le_lv G k)
  rw [Nat.size_pow] at h
  omega

section

variable {S' : Prog} (hS' : S'.WellScoped 1)
  (hsem : ∀ x : BitStr, Halts S' (encode x) ↔
    (1 : ℝ) / 2 < quantumValue (tabL G U x (C G)).game)
  (M : Prog) (lam : ℕ)
  (hb : (Vhalt G U UT S' M lam).IsBounded lam)
  (hpoly : ∀ n, 2 ≤ n → G.bound.eval (n + lam) ≤ n ^ lam)

include hS' hsem hb hpoly

/-- The compressed verifier of `𝒱^halt`, the same at every level. -/
noncomputable abbrev W (S' M : Prog) (lam : ℕ) : Verifier 7 :=
  G.output ((Vhalt G U UT S' M lam).sampler.prog, (Vhalt G U UT S' M lam).decider.prog) lam

/-- The first branch fires: `M` halts within `Nat.size n`. -/
def branch1 (M : Prog) (n : ℕ) : Prop := (evalWithin M .nil (Nat.size n)).isSome = true

/-- The second branch fires: the search halts within `Nat.size n`. -/
def branch2 (S' M : Prog) (lam n : ℕ) : Prop :=
  (evalWithin (searchP S' lam (dec G U UT S' M lam)) .nil (Nat.size n)).isSome = true

omit hS' hsem hb hpoly in
theorem branch_mono {p : Prog} {n n' : ℕ} (h : Nat.size n ≤ Nat.size n')
    (hp : (evalWithin p .nil (Nat.size n)).isSome = true) :
    (evalWithin p .nil (Nat.size n')).isSome = true := by
  obtain ⟨r, t, ht, hr⟩ := (evalWithin_isSome_iff _ _ _).1 hp
  exact (evalWithin_isSome_iff _ _ _).2 ⟨r, t, ht.trans h, hr⟩

omit hS' hsem hb hpoly in
theorem branch1_of_halts {M : Prog} (hM : Halts M .nil) :
    ∃ k, ∀ n, k ≤ Nat.size n → branch1 M n := by
  obtain ⟨r, t, hr⟩ := hM
  exact ⟨t, fun n hn => (evalWithin_isSome_iff _ _ _).2 ⟨r, t, hn, hr⟩⟩

omit hS' hsem hb hpoly in
theorem not_branch1_of_not_halts {M : Prog} (hM : ¬ Halts M .nil) (n : ℕ) : ¬ branch1 M n := by
  intro h
  obtain ⟨r, t, -, hr⟩ := (evalWithin_isSome_iff _ _ _).1 h
  exact hM ⟨r, t, hr⟩

/-! ## The acceptance of `𝒱^halt` at a level, by branch -/

omit hS' hsem hb hpoly in
theorem accepts_diag_of_branch1 {n : ℕ} (h1 : branch1 M n)
    (x y : (Vhalt G U UT S' M lam).Questions n) :
    (Vhalt G U UT S' M lam).decider.Accepts n (CL.toBits x) (CL.toBits y) [] [] := by
  unfold branch1 at h1
  rw [accepts_iff, if_pos h1]
  exact ⟨CL.length_toBits _, CL.length_toBits _, trivial⟩

omit hS' hsem hb hpoly in
theorem rejects_all_of_branch2 {n : ℕ} (h1 : ¬ branch1 M n) (h2 : branch2 G U UT S' M lam n)
    (x y a b : BitStr) : ¬ (Vhalt G U UT S' M lam).decider.Accepts n x y a b := by
  unfold branch1 at h1
  unfold branch2 at h2
  rw [accepts_iff, if_neg h1, if_pos h2]
  exact fun h => h.2.2

omit hS' hsem hb hpoly in
theorem accepts_iff_W {n : ℕ} (h1 : ¬ branch1 M n) (h2 : ¬ branch2 G U UT S' M lam n)
    (x y a b : BitStr) :
    (Vhalt G U UT S' M lam).decider.Accepts n x y a b ↔
      (W G U UT S' M lam).decider.Accepts n x y a b := by
  unfold branch1 at h1
  unfold branch2 at h2
  rw [accepts_iff, if_neg h1, if_neg h2]
  constructor
  · exact fun h => h.2.2
  · intro h
    have hl := (W G U UT S' M lam).accepts_length n x y a b h
    rw [G.output_sampler] at hl
    exact ⟨hl.1, hl.2, h⟩

omit hS' hsem hb hpoly in
theorem W_sampler : (W G U UT S' M lam).sampler = (Vhalt G U UT S' M lam).sampler :=
  G.output_sampler _ _

omit hS' hsem hb hpoly in
/-- Below the first branch, `𝒱^halt` rejects every answer longer than the compressed bound. -/
theorem rejectsLong_of_not_branch1 {n : ℕ} (h1 : ¬ branch1 M n) :
    (Vhalt G U UT S' M lam).RejectsLong n (G.bound.eval (n + lam)) := by
  intro x y a b hab hacc
  unfold branch1 at h1
  rw [accepts_iff, if_neg h1] at hacc
  split_ifs at hacc with h2
  · exact hacc.2.2
  · exact G.output_rejects_long _ _ _ _ _ _ _ hab hacc.2.2

/-! ## The two classes and the compression steps -/

/-- The class `A` at level `n`: a value-`1` PCC strategy with answers of length at most `n ^ λ`. -/
def A (S' M : Prog) (lam n : ℕ) : Prop := (Vhalt G U UT S' M lam).HasPerfectPCC n (n ^ lam)

/-- The class `B` at level `n`: value at most `1/2` with answers of length at most `n ^ λ`. -/
def B (S' M : Prog) (lam n : ℕ) : Prop := (Vhalt G U UT S' M lam).valStar n (n ^ lam) ≤ 1 / 2

omit hS' hsem hb hpoly in
theorem A_of_branch1 {n : ℕ} (h1 : branch1 M n) : A G U UT S' M lam n :=
  (Vhalt G U UT S' M lam).hasPerfectPCC_of_accepts_diagonal ⟨[], by simp⟩
    (accepts_diag_of_branch1 G U UT M lam h1)

omit hS' hsem hb hpoly in
theorem B_of_branch2 {n : ℕ} (h1 : ¬ branch1 M n) (h2 : branch2 G U UT S' M lam n) :
    B G U UT S' M lam n := by
  unfold B
  rw [(Vhalt G U UT S' M lam).valStar_eq_zero_of_rejects_all
    (rejects_all_of_branch2 G U UT M lam h1 h2)]
  norm_num

omit hS' hsem hpoly in
/-- **Completeness carried down a level**, where neither branch fires. -/
theorem A_step {n : ℕ} (hn : C G ≤ n) (h1 : ¬ branch1 M n) (h2 : ¬ branch2 G U UT S' M lam n)
    (hA : A G U UT S' M lam (2 ^ n)) :
    (Vhalt G U UT S' M lam).HasPerfectPCC n (G.bound.eval (n + lam)) := by
  have hW := G.completeness _ lam n hb ((C₀_le_C G).trans hn) hA
  exact ((Vhalt G U UT S' M lam).hasPerfectPCC_congr (W_sampler G U UT M lam)
    (accepts_iff_W G U UT M lam h1 h2)).2 hW

omit hS' hsem in
theorem A_step' {n : ℕ} (hn : C G ≤ n) (h1 : ¬ branch1 M n) (h2 : ¬ branch2 G U UT S' M lam n)
    (hA : A G U UT S' M lam (2 ^ n)) : A G U UT S' M lam n :=
  (Vhalt G U UT S' M lam).hasPerfectPCC_of_le (hpoly n ((two_le_C G).trans hn))
    (A_step G U UT M lam hb hn h1 h2 hA)

omit hS' hsem in
/-- **Soundness carried down a level**, where neither branch fires. -/
theorem B_step {n : ℕ} (hn : C G ≤ n) (h1 : ¬ branch1 M n) (h2 : ¬ branch2 G U UT S' M lam n)
    (hB : B G U UT S' M lam (2 ^ n)) : B G U UT S' M lam n := by
  have hW := G.soundness _ lam n hb ((C₀_le_C G).trans hn) hB
  have hV : (Vhalt G U UT S' M lam).valStar n (G.bound.eval (n + lam)) ≤ 1 / 2 := by
    rw [(Vhalt G U UT S' M lam).valStar_congr (W_sampler G U UT M lam)
      (accepts_iff_W G U UT M lam h1 h2)]
    exact hW
  unfold B
  rw [(Vhalt G U UT S' M lam).valStar_eq_of_rejects (hpoly n ((two_le_C G).trans hn))
    (rejectsLong_of_not_branch1 G U UT M lam h1)]
  exact hV

/-! ## The search and the start level -/

omit hpoly in
/-- The search halts exactly when the start level has value above `1/2`. -/
theorem halts_search_iff :
    Halts (searchP S' lam (dec G U UT S' M lam)) .nil ↔
      (1 : ℝ) / 2 < (Vhalt G U UT S' M lam).valStar (C G) (G.bound.eval (C G + lam)) := by
  rw [halts_searchP_iff hS', hsem]
  have hb' : (Vof G U (descOf lam (dec G U UT S' M lam))).IsBounded
      (descLam (descOf lam (dec G U UT S' M lam))) := by
    rw [descLam_descOf, ← Vhalt_eq_Vof]; exact hb
  rw [tabL_value G U _ _ hb' (two_le_C G), ansBound, descLam_descOf, ← Vhalt_eq_Vof]

omit hpoly in
theorem branch2_of_lt (h : (1 : ℝ) / 2 <
      (Vhalt G U UT S' M lam).valStar (C G) (G.bound.eval (C G + lam))) :
    ∃ k, ∀ n, k ≤ Nat.size n → branch2 G U UT S' M lam n := by
  obtain ⟨r, t, hr⟩ := (halts_search_iff G U UT hS' hsem M lam hb).2 h
  exact ⟨t, fun n hn => (evalWithin_isSome_iff _ _ _).2 ⟨r, t, hn, hr⟩⟩

omit hpoly in
theorem lt_of_branch2 {n : ℕ} (h2 : branch2 G U UT S' M lam n) :
    (1 : ℝ) / 2 < (Vhalt G U UT S' M lam).valStar (C G) (G.bound.eval (C G + lam)) := by
  rw [← halts_search_iff G U UT hS' hsem M lam hb]
  obtain ⟨r, t, -, hr⟩ := (evalWithin_isSome_iff _ _ _).1 h2
  exact ⟨r, t, hr⟩

omit hS' hsem hb in
/-- The start level is in `B` only if its value is at most `1/2` — with the answer bound of the
statement, once the first branch does not fire there. -/
theorem le_of_B_start (h1 : ¬ branch1 M (C G)) (hB : B G U UT S' M lam (C G)) :
    (Vhalt G U UT S' M lam).valStar (C G) (G.bound.eval (C G + lam)) ≤ 1 / 2 := by
  unfold B at hB
  rwa [(Vhalt G U UT S' M lam).valStar_eq_of_rejects (hpoly _ (two_le_C G))
    (rejectsLong_of_not_branch1 G U UT M lam h1)] at hB

/-! ## The two cases -/

omit hS' hsem in
/-- Below a level where the search fires while `M` has not halted, every level of the recursion
is in `B`. -/
theorem B_below (j₀ : ℕ) (hnot : ¬ branch1 M (lv G j₀))
    (hfire : branch2 G U UT S' M lam (lv G j₀)) :
    ∀ i j, j + i = j₀ → B G U UT S' M lam (lv G j) := by
  intro i
  induction i with
  | zero =>
    intro j hj
    rw [Nat.add_zero] at hj
    subst hj
    exact B_of_branch2 G U UT M lam hnot hfire
  | succ i ih =>
    intro j hj
    have hjle : Nat.size (lv G j) ≤ Nat.size (lv G j₀) :=
      Nat.size_le_size (lv_mono G (by omega))
    have h1 : ¬ branch1 M (lv G j) := fun h => hnot (branch_mono hjle h)
    by_cases h2 : branch2 G U UT S' M lam (lv G j)
    · exact B_of_branch2 G U UT M lam h1 h2
    · have hnext := ih (j + 1) (by omega)
      rw [lv_succ] at hnext
      exact B_step G U UT M lam hb hpoly (C_le_lv G j) h1 h2 hnext

/-- **The halting case**: `𝒱^halt` has a value-`1` PCC strategy at level `C`. -/
theorem hasPerfectPCC_of_halts (hM : Halts M .nil) :
    (Vhalt G U UT S' M lam).HasPerfectPCC (C G) (G.bound.eval (C G + lam)) := by
  obtain ⟨T₀, hT₀⟩ := branch1_of_halts hM
  -- the search never fires while `M` has not halted: it would put the start level in `B`
  have hno2 : ∀ j, ¬ branch1 M (lv G j) → ¬ branch2 G U UT S' M lam (lv G j) := by
    intro j h1 h2
    have hB := B_below G U UT M lam hb hpoly j h1 h2 j 0 (by omega)
    rw [lv_zero] at hB
    have h1C : ¬ branch1 M (C G) := fun h =>
      h1 (branch_mono (Nat.size_le_size (C_le_lv G j)) h)
    exact absurd (lt_of_branch2 G U UT hS' hsem M lam hb h2)
      (not_lt.2 (le_of_B_start G U UT M lam hpoly h1C hB))
  -- from a level where `M` has halted, every level of the recursion is in `A`
  have hA : ∀ k j, T₀ ≤ Nat.size (lv G (j + k)) → A G U UT S' M lam (lv G j) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [Nat.add_zero] at hj
      exact A_of_branch1 G U UT M lam (hT₀ _ hj)
    | succ k ih =>
      intro j hj
      by_cases h1 : branch1 M (lv G j)
      · exact A_of_branch1 G U UT M lam h1
      · have hnext := ih (j + 1) (by rw [show j + 1 + k = j + (k + 1) by omega]; exact hj)
        rw [lv_succ] at hnext
        exact A_step' G U UT M lam hb hpoly (C_le_lv G j) h1 (hno2 j h1) hnext
  -- at the start level
  by_cases h1 : branch1 M (C G)
  · exact (Vhalt G U UT S' M lam).hasPerfectPCC_of_accepts_diagonal ⟨[], by simp⟩
      (accepts_diag_of_branch1 G U UT M lam h1)
  · have h2 : ¬ branch2 G U UT S' M lam (C G) := hno2 0 h1
    obtain ⟨k, hk⟩ := exists_le_size_lv G T₀
    have hk' : T₀ ≤ Nat.size (lv G (1 + k)) := by
      rw [show 1 + k = k + 1 by omega, lv_succ]
      exact hk.trans (Nat.size_le_size Nat.lt_two_pow_self.le)
    have hnext := hA k 1 hk'
    rw [lv_succ, lv_zero] at hnext
    exact A_step G U UT M lam hb le_rfl h1 h2 hnext

/-- **The non-halting case**: `val*(𝒱^halt_C) ≤ 1/2`. -/
theorem valStar_le_of_not_halts (hM : ¬ Halts M .nil) :
    (Vhalt G U UT S' M lam).valStar (C G) (G.bound.eval (C G + lam)) ≤ 1 / 2 := by
  have hfalse := not_branch1_of_not_halts hM
  by_contra hlt
  obtain ⟨k₁, hk₁⟩ := branch2_of_lt G U UT hS' hsem M lam hb (not_le.1 hlt)
  have hB : ∀ k j, k₁ ≤ Nat.size (lv G (j + k)) → B G U UT S' M lam (lv G j) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [Nat.add_zero] at hj
      exact B_of_branch2 G U UT M lam (hfalse _) (hk₁ _ hj)
    | succ k ih =>
      intro j hj
      by_cases h2 : branch2 G U UT S' M lam (lv G j)
      · exact B_of_branch2 G U UT M lam (hfalse _) h2
      · have hnext := ih (j + 1) (by rw [show j + 1 + k = j + (k + 1) by omega]; exact hj)
        rw [lv_succ] at hnext
        exact B_step G U UT M lam hb hpoly (C_le_lv G j) (hfalse _) h2 hnext
  obtain ⟨k, hk⟩ := exists_le_size_lv G k₁
  have hfin := hB k 0 (by simpa using hk)
  rw [lv_zero] at hfin
  exact hlt (le_of_B_start G U UT M lam hpoly (hfalse _) hfin)

end

end MIPRE.Halting

end

/- MIPRE.Foundations.Halting.Paper.Build -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Building the decider `𝒟^halt` from `(M, λ)`, in polynomial time

The class verifier of the polynomial-time halting reduction runs, on input `z`, the verifier
`𝒱^halt M λ` of `Paper/Decider.lean` for the machine `M = R z` at the parameter
`λ = Λ₀ + 4|M|`; so it must compute the description of `dec M λ` from `M` and `λ`. That
description is a fixed tree with `M`'s and `λ`'s encodings at two positions (`Paper/Size.lean`
computed its size): `dec M λ = hardcode K (encode K)` for `K = kleeneProg univ F`, and `F`'s
code holds `body`, `M` and `λ` as constants. `decBuild` assembles the tree with `pair` and
`const` over `Data` (`kleeneData`, `fcodeData`, `fixData` are the three shapes) and is a
`PolyTimeFun (Prog × ℕ) Prog`. Beside it, `lamF` computes the parameter `Λ₀ + 4|M|` and
`cutF K D` the answer cutoff `2 ^ (K + D · |λ|)` that the class decider applies before running
`𝒱^halt`'s decider — a power of two so that it can be computed from `|λ|` in unary
(`expBits`), and polynomial in `λ` since `2 ^ |λ| ≤ 32 λ ^ 4`.
-/

namespace MIPRE.Halting

open Cost Cost.Prog Cost.PolyTimeFun

variable (G : GapCompression) (U : UniversalMachine) (UT : ClockedUniversalMachine)

/-! ## The three shapes -/

/-- The description of `F.code` from those of `body`, `M` and `λ`. -/
def fcodeData (bodyD MD lamD : Data) : Data :=
  .cons (.ofNat 4) (.cons (.cons (.ofNat 2) (.cons (.cons (.ofNat 6) bodyD) (.cons (.ofNat 2)
    (.cons (.cons (.ofNat 6) MD) (.cons (.ofNat 2) (.cons (.cons (.ofNat 6) lamD)
      (.cons (.ofNat 0) (.ofNat 0)))))))) smnProg.toData)

theorem toData_F_code (S' M : Prog) (lam : ℕ) :
    (F G U UT S' M lam).code.toData =
      fcodeData (body G U UT S').toData M.toData (encode lam) := rfl

/-- The description of `kleeneProg univ F` from those of `univ` and `F.code`. -/
def kleeneData (univD fD : Data) : Data :=
  .cons (.ofNat 3) (.cons (.ofNat 0) (.cons (.cons (.ofNat 1) .nil) (.cons (.ofNat 4)
    (.cons (.cons (.ofNat 2) (.cons (.cons (.ofNat 0) (.ofNat 0)) (.cons (.ofNat 0) (.ofNat 0))))
      (.cons (.ofNat 4) (.cons (.cons (.ofNat 4) (.cons (.cons (.ofNat 0) (.ofNat 0))
        smnProg.toData)) (.cons (.ofNat 4) (.cons (.cons (.ofNat 4) (.cons (.cons (.ofNat 0)
          (.ofNat 0)) fD)) (.cons (.ofNat 4) (.cons (.cons (.ofNat 2) (.cons (.cons (.ofNat 0)
            (.ofNat 0)) (.cons (.ofNat 0) (.ofNat 4)))) (.cons (.ofNat 4) (.cons (.cons (.ofNat 0)
              (.ofNat 0)) univD))))))))))))

theorem toData_kleeneProg (univ : Prog) (F : PolyTimeFun Prog Prog) :
    (kleeneProg univ F).toData = kleeneData univ.toData F.code.toData := rfl

/-- The description of `hardcode K (encode K)` from that of `K`. -/
def fixData (kD : Data) : Data :=
  .cons (.ofNat 4) (.cons (.cons (.ofNat 2) (.cons (.cons (.ofNat 6) kD) (.cons .nil .nil))) kD)

theorem toData_kleeneFix (F : PolyTimeFun Prog Prog) :
    (kleeneFix U F).toData = fixData (kleeneProg U.univ F).toData := rfl

/-! ## The shapes as polynomial-time functions -/

/-- `fcodeData bodyD` on `(M, λ)`, as nested pairs of `Data`. -/
noncomputable def fcodeF (bodyD : Data) : PolyTimeFun (Prog × ℕ) Data :=
  cast (pair (const (Data.ofNat 4)) (pair (pair (const (Data.ofNat 2))
    (pair (pair (const (Data.ofNat 6)) (const bodyD)) (pair (const (Data.ofNat 2))
      (pair (pair (const (Data.ofNat 6)) (progData.comp fst)) (pair (const (Data.ofNat 2))
        (pair (pair (const (Data.ofNat 6)) (natData.comp snd))
          (const (Data.cons (.ofNat 0) (.ofNat 0)))))))))
    (const smnProg.toData)))
    (fun p => fcodeData bodyD p.1.toData (encode p.2)) (fun _ => rfl)

@[simp] theorem fcodeF_apply (bodyD : Data) (p : Prog × ℕ) :
    fcodeF bodyD p = fcodeData bodyD p.1.toData (encode p.2) := rfl

/-- `kleeneData univD` on `fD`, as nested pairs of `Data`. -/
noncomputable def kleeneF (univD : Data) : PolyTimeFun Data Data :=
cast (pair (const (Data.ofNat 3)) (pair (const (Data.ofNat 0)) (pair (const (Data.cons (.ofNat
    1) .nil)) (pair (const (Data.ofNat 4)) (pair (const (Data.cons (.ofNat 2) (.cons (.cons
    (.ofNat 0) (.ofNat 0)) (.cons (.ofNat 0) (.ofNat 0))))) (pair (const (Data.ofNat 4)) (pair
    (const (Data.cons (.ofNat 4) (.cons (.cons (.ofNat 0) (.ofNat 0)) smnProg.toData))) (pair
    (const (Data.ofNat 4)) (pair (pair (const (Data.ofNat 4)) (pair (const (Data.cons (.ofNat 0)
    (.ofNat 0))) (id Data))) (pair (const (Data.ofNat 4)) (pair (const (Data.cons (.ofNat 2)
    (.cons (.cons (.ofNat 0) (.ofNat 0)) (.cons (.ofNat 0) (.ofNat 4))))) (const (Data.cons
    (.ofNat 4) (.cons (.cons (.ofNat 0) (.ofNat 0)) univD))))))))))))))
    (kleeneData univD) (fun _ => rfl)

@[simp] theorem kleeneF_apply (univD fD : Data) : kleeneF univD fD = kleeneData univD fD := rfl

/-- `fixData` on `kD`, as nested pairs of `Data`. -/
noncomputable def fixF : PolyTimeFun Data Data :=
  cast (pair (const (Data.ofNat 4)) (pair (pair (const (Data.ofNat 2))
    (pair (pair (const (Data.ofNat 6)) (id Data)) (const (Data.cons .nil .nil)))) (id Data)))
    fixData (fun _ => rfl)

@[simp] theorem fixF_apply (kD : Data) : fixF kD = fixData kD := rfl

/-- **The decider's description from `(M, λ)`**, in polynomial time. -/
noncomputable def decBuild (S' : Prog) : PolyTimeFun (Prog × ℕ) Prog :=
  cast (fixF.comp ((kleeneF U.univ.toData).comp (fcodeF (body G U UT S').toData)))
    (fun p => dec G U UT S' p.1 p.2) (fun p => by
      show (dec G U UT S' p.1 p.2).toData = _
      rw [dec, toData_kleeneFix, toData_kleeneProg, toData_F_code]
      rfl)

@[simp] theorem decBuild_apply (S' : Prog) (p : Prog × ℕ) :
    decBuild G U UT S' p = dec G U UT S' p.1 p.2 := rfl

/-! ## The parameter and the cutoff -/

/-- `M ↦ Λ₀ + 4|M|`: the size of `M` in unary, four copies, plus the constant, read in
binary. -/
noncomputable def lamF (Λ₀ : ℕ) : PolyTimeFun Prog ℕ :=
  addUnary.comp (pair (const Λ₀) ((unaryMul 4).comp (encodedSizeU Prog)))

@[simp] theorem lamF_apply (Λ₀ : ℕ) (M : Prog) : lamF Λ₀ M = Λ₀ + 4 * esize M := by
  show Λ₀ + (unaryMul 4 (unary (esize M))).length = _
  rw [unaryMul_apply]
  simp [unary]

/-- `λ ↦ 2 ^ (K + D · |λ|)`: the answer cutoff of the class decider. -/
noncomputable def cutF (K D : ℕ) : PolyTimeFun ℕ ℕ :=
  expBits.comp ((addConstU K).comp ((unaryMul D).comp (encodedSizeU ℕ)))

@[simp] theorem cutF_apply (K D lam : ℕ) : cutF K D lam = 2 ^ (K + D * esize lam) := by
  show 2 ^ (addConstU K (unaryMul D (unary (esize lam)))).length = _
  rw [unaryMul_apply, addConstU_apply]
  simp [unary]

/-- A bit string of length `k` encodes to at least `2k + 1` nodes. -/
theorem esize_bitStr_ge (l : BitStr) : 2 * l.length + 1 ≤ esize l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [esize_bitStr_cons]
    have := Data.size_pos (Data.ofBool b)
    simp only [List.length_cons]
    omega

/-- A bit string of length `k` encodes to at most `4k + 1` nodes. -/
theorem esize_bitStr_le (l : BitStr) : esize l ≤ 4 * l.length + 1 := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [esize_bitStr_cons]
    have := Data.size_ofBool b
    simp only [List.length_cons]
    omega

/-- The binary length of `n` is at most the size of its encoding. -/
theorem size_le_esize (n : ℕ) : Nat.size n ≤ esize n := by
  have h1 : esize n.bits = esize n := rfl
  have h2 := esize_bitStr_ge n.bits
  rw [← Nat.size_eq_bits_len]
  omega

/-- A polynomial with natural coefficients is at most `A · (x + 1) ^ D`, for `A` the sum of
its coefficients and `D` its degree. -/
theorem polynomial_eval_le (P : Polynomial ℕ) (x : ℕ) :
    P.eval x ≤ (∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i) * (x + 1) ^ P.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
  calc x ^ i ≤ (x + 1) ^ i := Nat.pow_le_pow_left (by omega) i
    _ ≤ (x + 1) ^ P.natDegree :=
      Nat.pow_le_pow_right (by omega) (by simpa [Nat.lt_succ_iff] using hi)

/-- **The cutoff dominates the compressor's bound**: for `K` large enough in terms of `G` and
`C`, `poly(C, λ) ≤ 2 ^ (K + deg · |λ|)` for every `λ`, where `deg` is the degree of
`G.bound`. -/
theorem exists_cut_ge : ∃ K, ∀ lam : ℕ,
    G.bound.eval (C G + lam) ≤ 2 ^ (K + G.bound.natDegree * esize lam) := by
  set A := ∑ i ∈ Finset.range (G.bound.natDegree + 1), G.bound.coeff i
  set D := G.bound.natDegree
  obtain ⟨K, hK⟩ : ∃ K, A * (C G + 2) ^ D ≤ 2 ^ K :=
    ⟨A * (C G + 2) ^ D, (Nat.lt_two_pow_self).le⟩
  refine ⟨K, fun lam => (polynomial_eval_le _ _).trans ?_⟩
  have h1 : lam < 2 ^ esize lam :=
    (Nat.lt_size_self lam).trans_le
      (Nat.pow_le_pow_right (by norm_num) (size_le_esize lam))
  have h2 : C G + lam + 1 ≤ (C G + 2) * 2 ^ esize lam := by
    have : 1 ≤ 2 ^ esize lam := Nat.one_le_two_pow
    nlinarith
  calc A * (C G + lam + 1) ^ D ≤ A * ((C G + 2) * 2 ^ esize lam) ^ D :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 D)
    _ = A * (C G + 2) ^ D * 2 ^ (D * esize lam) := by rw [mul_pow, ← pow_mul', mul_assoc]
    _ ≤ 2 ^ K * 2 ^ (D * esize lam) := Nat.mul_le_mul_right _ hK
    _ = 2 ^ (K + D * esize lam) := by rw [← pow_add]

end MIPRE.Halting

end


