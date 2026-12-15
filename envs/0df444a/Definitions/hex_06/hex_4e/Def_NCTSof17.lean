-- Prove2me | Definitions.hex_06.hex_4e.Def_NCTSof17
-- name    : NCTSof17
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:22:07.265842+00:00
-- url     : https://prove2.me/theorems/064ec8b6-32ee-577e-8a6f-bae4ced4a5e9
-- title:
--   Verifier instantiation and search for strict thresholds
-- statement:
--   Instantiation turns program data into a concrete finite verifier. Serial simulation and the semidecision interface allow a strict lower bound on a game value to serve as a finite search witness.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Halting/Semidecider.lean
--   Companion modules in the same revision include MIPRE.Foundations.Halting.Instantiation, MIPRE.Foundations.Halting.Serial, MIPRE.Foundations.Halting.Semidecide.

import Mathlib.Tactic.Linarith
import Definitions.hex_b9.hex_2c.Def_NCTSof15
import Definitions.hex_74.hex_8f.Def_NCTSof16
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_7b.hex_30.Def_NCTSof12
import Definitions.hex_13.hex_79.Def_NCTSof13

/- MIPRE.Foundations.Halting.Instantiation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The halting reduction, assembled

Blueprint `thm:halting`: the computable map from machines to game descriptions whose game has
value `1` when the machine halts and value at most `1/2` when it does not. It is proved here
from gap-preserving compression as a hypothesis (`MIPRE.GapCompression`, blueprint
`thm:compression`) through the per-level compressibility criterion
(`MIPRE.Cost.compressibility_criterion_levels`, blueprint `lem:compressible-criterion`),
along the dictionary of blueprint `rem:compression-abstract`.

## What a string denotes

A string is a *description*, never a game: a pair `(λ, 𝒟)` of a compression parameter and a
decider program, serialized by `Data.toBitsPost` and read back by `Data.parse`. Every string
names such a pair — `descLam` normalizes the parameter (`Data.natOf`), `descDecD` is the
decider as the datum it is — so no validity condition on strings appears anywhere. The
verifier it denotes is

  `Vof x = (S^compr_{descLam x}, wrap (descDecD x))`   (`Verifier.ofSamplerDeciderD`),

the compressed sampler at the string's own parameter (which depends on `λ` alone, blueprint
`lem:compress-sampler-indep`, the field `GapCompression.sampler`) together with the string's
decider, run by the universal machine, wrapped in the question-length check of
`def:normal-verifier` (`Decider.wrap`). That the decider is a datum and not a decoded program
is deliberate: a datum that is not an encoding still names a verifier, whatever the interpreter
does with it, and the compressor's decider of O4 can copy a datum into a syntax tree where it
could not decode one. The
two classes of the criterion are then

  `classA n = {x | Vof x is n-bounded, rejects long answers, and 𝒱_n has a value-1 PCC strategy}`,
  `classB n = {x | Vof x is n-bounded, rejects long answers, and val*(𝒱_n) ≤ 1/2}`,

with answers cut at `ansBound x n = bound (n + descLam x)`, the length beyond which a
compressed decider with parameter `descLam x` rejects (`GapCompression.output_rejects_long`);
`Vof x` is not literally an output of `Compress`, so that field does not apply to it directly
— `ansBound` is the answer alphabet the classes are read with, and relating it to the
compressor's output is part of `Obligations.compr_spec`. Tying the boundedness parameter to
the level (`n`-bounded at level `n`) is what replaces the paper's choice of `λ` along the
recursion (blueprint `rem:compression-abstract`, item 1, and `lem:lambda`).

## Where the assembly is

`halting_reduction`, and the structure `MIPRE.Halting.Obligations` of what it still owes, are
in `Halting/Reduction.lean`, which sits below this file, `Halting/Strings.lean` and
`Halting/Semidecider.lean` in the import order, so that the two distinguished strings (O1) and
the semidecider (O3) are applied there as theorems rather than assumed as fields. What this
file contributes to it, beyond the objects above, is the tabulation:

* **O2** — the tabulation of `𝒱_n` as a game description matching it along relabelings of
  the two alphabets: `tab`, `tab_computable`, `tab_match`, `tab_value` and
  `gameValue_tab_eq_one`, in the last section of this file, which `halting_reduction` uses
  directly; the relabelings are `Verifier.tagEquiv` and
  `answerEquiv`, transported across the two sizes. Three features of their shape are
  deliberate and each is explained where it is stated: the match and the value hold of an
  `n`-bounded verifier and could not hold of every string, acceptance being `Σ₁` — while
  `dimOf_eq` and `margOf_eq`, budgeted from the compressed sampler's own time bound, hold at
  every string and every level; `tab_match` delivers the relabelings rather than only the
  value they equate, because `synval ≤ val*` points the wrong way for item 1 of `thm:halting`;
  and the game it matches is the *doubled* one, `(Vof G U x).doubledGame`, so that the
  diagonal a `GameData` vetoes carries no weight and no synchronicity is asked of the
  verifier. That last one is what makes the tabulation usable by O3, and the paragraph below
  the list says how.

O3 was recorded in `planning/h4-assembly.md` as "O2 plus a disjunction"; it is not, and the
reason is worth naming, because it shaped the tabulation.
`Halting.exists_sem_of_tab` needs the tabulation to have the value of `𝒱_n` at every
`n`-bounded string, in both directions, because `sem_spec` is an equivalence — while a match
against `(Vof G U x).game` gives that only where the verifier is also *synchronous* at `n`,
a `GameData` describing a synchronous game by construction
(`Verifier.isSynchronousAt_of_game_matches`), and `classB n` does not ask for synchronicity.
Three repairs were on the record in blueprint `lem:halting-semidecider`: tabulate on a doubled
question set so that the distribution avoids the diagonal, make `Decider.wrap` reject unequal
answers to equal questions so that every string names a synchronous verifier, or put
synchronicity into `classB` and pay for it in `compr_spec`. **The first is the one made**
(`Foundations/GameDouble.lean`, `Verifier.doubledGame`): it is the cheapest and the only one
that changes nothing outside the tabulation. So `tab_match` and `tab_value` below ask the
verifier's decider for nothing beyond `n`-boundedness, and `exists_sem_of_tab`'s `hval` is
`tab_value` itself.
-/

namespace MIPRE.Halting

open Cost
open HaltingGameValue (GameData)

/-! ## What a string denotes -/

/-- The compression parameter a string denotes: the left component of the data it parses to,
normalized to a canonical binary numeral (`Data.natOf`), so that every string names one. -/
def descLam (x : BitStr) : ℕ := Data.natOf (Data.parse x).left

/-- The decider a string denotes: the right component of the data it parses to, a datum that
the universal machine runs (`Verifier.ofSamplerDeciderD`). It need not be the encoding of a
program; every string names one. -/
def descDecD (x : BitStr) : Data := (Data.parse x).right

/-- The string denoting a parameter and a decider: the postorder serialization of the pair. -/
def descOf (lam : ℕ) (dec : Prog) : BitStr :=
  (Data.cons (encode lam) (encode dec)).toBitsPost

@[simp] theorem descLam_descOf (lam : ℕ) (dec : Prog) : descLam (descOf lam dec) = lam := by
  simp [descLam, descOf]

@[simp] theorem descDecD_descOf (lam : ℕ) (dec : Prog) :
    descDecD (descOf lam dec) = encode dec := by
  simp [descDecD, descOf]

/-! ## The verifier a string denotes, and the two classes -/

variable (G : GapCompression) (U : UniversalMachine)

/-- **The verifier a string denotes**: the compressed sampler at the string's own parameter,
and the string's decider — a datum, run by the universal machine — wrapped in the
question-length check. Every string denotes one, well formed or not. -/
def Vof (x : BitStr) : Verifier 7 :=
  Verifier.ofSamplerDeciderD U (G.sampler (descLam x)) (descDecD x)

/-- The answer-length budget the classes are read with at level `n`: the bound a compressed
decider with the string's parameter obeys at index `n`. -/
def ansBound (x : BitStr) (n : ℕ) : ℕ := G.bound.eval (n + descLam x)

/-! ### The answer budget of a short description

What obligation O4 needs of `ansBound`: on a string short enough to have come out of the
compressibility criterion, the budget the classes are read with at level `2n + 1` is below the
budget `GapCompression.completeness` supplies strategies at. Both bounds are exponential in
`n`; the point is which exponent, and the string's own parameter is what could have broken it.
-/

/-- **A string denotes a parameter exponential in its length at worst.** The parameter is the
number the left component of the parsed datum denotes, and parsing a string of length `L`
yields a datum of size at most `L` (`Data.size_parse_le`), which denotes a number below
`2 ^ L` (`Data.natOf_lt`). -/
theorem descLam_lt (x : BitStr) : descLam x < 2 ^ max 1 x.length :=
  lt_of_lt_of_le (Data.natOf_lt _)
    (Nat.pow_le_pow_right (by norm_num)
      ((Machine.size_left_le _).trans (Data.size_parse_le x)))

/-- The form the criterion's length bound is used in: `compr_spec`'s hypothesis
`x.length ≤ n + 1` caps the denoted parameter at `2 ^ (n + 1)`. -/
theorem descLam_lt_of_length_le {x : BitStr} {n : ℕ} (h : x.length ≤ n + 1) :
    descLam x < 2 ^ (n + 1) :=
  lt_of_lt_of_le (descLam_lt x) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **The answer budget of level `2n + 1` fits under the compression theorem's.** For `λ` and
`n` above thresholds depending only on `G.bound`, a string of length at most `n + 1` has
`ansBound G x (2n+1) ≤ (2 ^ n) ^ λ` --- the budget at which `GapCompression.completeness`
takes its hypothesis. With `Verifier.hasPerfectPCC_of_le` this is what carries a value-`1` PCC
strategy from membership in `classA G U (2 * n + 1)` into that clause, and it is why
`Obligations.compr_spec` carries the length bound: `ansBound` grows with the string's own
parameter, so without it no pair of thresholds would do.

The thresholds are `λ ≥ 2 · deg(bound) + 1` and `n ≥ log₂(‖bound‖) + 2 · deg(bound) + 1`,
where `‖bound‖` is the sum of its coefficients; note they are set by the *polynomial* `bound`,
not by `G.deg`, which grades running times in the input size instead. -/
theorem exists_ansBound_le (G : GapCompression) :
    ∃ lam₀ n₀ : ℕ, ∀ (x : BitStr) (lam n : ℕ), lam₀ ≤ lam → n₀ ≤ n → x.length ≤ n + 1 →
      ansBound G x (2 * n + 1) ≤ (2 ^ n) ^ lam := by
  obtain ⟨D, hD⟩ : ∃ D, D = G.bound.natDegree := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i ∈ Finset.range (G.bound.natDegree + 1), G.bound.coeff i :=
    ⟨_, rfl⟩
  have hQ : ∀ y, 1 ≤ y → G.bound.eval y ≤ A * y ^ D := fun y hy => by
    rw [hA, hD]; exact polynomial_eval_le_sum_coeff_mul_pow G.bound hy
  refine ⟨2 * D + 1, Nat.size A + 2 * D + 1, fun x lam n hlam hn hx => ?_⟩
  have hdl : descLam x < 2 ^ (n + 1) := descLam_lt_of_length_le hx
  have h1 : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self
  have h2 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have h3 : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
  have hm : 2 * n + 1 + descLam x ≤ 2 ^ (n + 2) := by omega
  have hev : G.bound.eval (2 * n + 1 + descLam x) ≤ A * (2 ^ (n + 2)) ^ D :=
    (polynomial_eval_mono G.bound hm).trans (hQ _ Nat.one_le_two_pow)
  have key : Nat.size A + (n + 2) * D ≤ n * lam := by
    have h : Nat.size A + 2 * D ≤ n := by omega
    have e1 : Nat.size A + (n + 2) * D = Nat.size A + 2 * D + n * D := by ring
    have e2 : n * (2 * D + 1) = n + (n * D + n * D) := by ring
    refine le_trans ?_ (Nat.mul_le_mul_left n hlam)
    rw [e1, e2]
    exact Nat.add_le_add h (Nat.le_add_right _ _)
  calc ansBound G x (2 * n + 1) ≤ A * (2 ^ (n + 2)) ^ D := hev
    _ ≤ 2 ^ Nat.size A * (2 ^ (n + 2)) ^ D :=
        Nat.mul_le_mul_right _ (Nat.lt_size_self A).le
    _ = 2 ^ (Nat.size A + (n + 2) * D) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (n * lam) := Nat.pow_le_pow_right (by norm_num) key
    _ = (2 ^ n) ^ lam := by rw [← pow_mul]

/-- **The class `A` at level `n`**: the strings whose verifier is `n`-bounded and whose `n`-th
game has a value-`1` PCC strategy. -/
def classA (n : ℕ) : Set BitStr := {x | (Vof G U x).InClassA n (ansBound G x n)}

/-- **The class `B` at level `n`, in the value model `ω`**: the strings whose verifier is
`n`-bounded, rejects long answers, and whose `n`-th game has value at most `1/2` in the model.
At `ValueModel.tensor` this is the class of the halting reduction of `MIP* = RE`; at
`ValueModel.commuting`, the one of `MIP^co = coRE`. -/
def classB (ω : ValueModel) (n : ℕ) : Set BitStr :=
  {x | (Vof G U x).InClassB ω n (ansBound G x n)}

theorem mem_classB_iff {ω : ValueModel} {n : ℕ} {x : BitStr} :
    x ∈ classB G U ω n ↔ (Vof G U x).InClassB ω n (ansBound G x n) := Iff.rfl

/-- The two classes are disjoint at every level: a perfect PCC strategy gives value `1`. -/
theorem notMem_classB_of_mem_classA {ω : ValueModel} {n : ℕ} {x : BitStr}
    (h : x ∈ classA G U n) : x ∉ classB G U ω n :=
  (Vof G U x).not_inClassB_of_inClassA ω h

/-! ## The tabulation of the verifier a string denotes

`tab x n` is the `GameData` for `(Vof G U x)`'s `n`-th game, and it is computable because it
is `Tabulate`'s `tabOf` — a function of two encoded programs and five numbers — fed what the
string and the level supply: the two programs, the sampler's dimension, the answer cut
`ansBound G x n`, and that same `ansBound` with `G.deg` as the budget of the sampler runs.
Two of the seven take work:

* `sampData x`, the encoded sampler program, is `G.samplerProg (descLam x)` encoded. A
  `PolyTimeFun` is not a Mathlib-computable function of its argument in any direct sense; what
  makes this go through is that it is run by the ambient machine on an encoded input
  (`Cost.PolyTimeFun.computable_encode_comp`).
* `decProgData x`, the encoded decider program, is the *wrapper* around the string's own
  decider (`Decider.wrap`, through `Verifier.ofSamplerDecider`). Encoding it means building
  `Cost.Prog.wrapCore`'s syntax tree directly in `Data` (`Cost.Prog.ProgD.dWrapCore`), because
  `Prog` is not a `Primcodable` and so no `Primrec` statement can mention it. The string's
  decider is the datum `descDecD x` and enters as it is.

The three bridges at the end — `accOf_iff`, `dimOf_eq`, `margOf_eq` — are what the rest of O2
rests on: the tabulated numbers *are* the verifier's own sampler and decider. `dimOf_eq` and
`margOf_eq` say so at every string and every level, their budget being the compressed
sampler's own (`sampler_timeBound`, from `GapCompression.sampler_time`); `accOf_iff` says so
on an `n`-bounded verifier, whose budget is the only one the string's own decider has.
-/

/-- The encoded sampler program of the verifier a string denotes. -/
def sampData (x : BitStr) : Data := encode (G.samplerProg (descLam x))

/-- The encoded decider program of the verifier a string denotes: the question-length wrapper
around the string's decider, built in `Data` rather than in `Prog`. -/
def decProgData (x : BitStr) : Data :=
  Prog.ProgD.dWrapCore (encode U.univ) (sampData G x) (descDecD x)

/-! The two concrete instantiations of `Tabulate`'s generic `Primrec` statements. `s` and `B`
are paired so that `n` stays at the depth it has in the tuple today: that is what keeps this
one instantiation cheap, and what lets `tabOf`'s argument list grow without re-running the
expensive `primrec_accOf`. -/

theorem primrec_dimOf_tuple (k : ℕ) :
    Primrec fun q : (Data × ℕ) × ℕ => dimOf q.1.1 q.2 k q.1.2 :=
  primrec_dimOf k (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.snd.comp Primrec.fst)

theorem primrec_tabOf_tuple (k : ℕ) :
    Primrec fun q : (Data × Data) × (ℕ × ℕ) × ℕ × ℕ =>
      tabOf q.1.1 q.1.2 q.2.1.1 q.2.2.1 q.2.1.2 k q.2.2.2 :=
  primrec_tabOf k (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
    (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

/-- **The tabulation of `(Vof G U x)`'s `n`-th game**, doubled and re-budgeted.  The sampler
runs under the budget the *compressed sampler's own* time bound supplies — coefficient
`ansBound G x n = G.bound.eval (n + descLam x)`, degree `G.deg` — neither of which needs
`(Vof G U x).IsBounded n`. -/
noncomputable def tab (x : BitStr) (n : ℕ) : GameData :=
  tabOf (sampData G x) (decProgData G U x)
    (dimOf (sampData G x) (ansBound G x n) G.deg n) (ansBound G x n) (ansBound G x n) G.deg n

/-! ### The tabulation is computable -/

theorem primrec_descLam : Primrec descLam :=
  Data.primrec_natOf.comp (Data.primrec_left.comp Data.primrec_parse)

theorem computable_sampData : Computable fun x : BitStr => sampData G x :=
  PolyTimeFun.computable_encode_comp G.samplerProg descLam
    (Data.primrec_encode_nat.comp primrec_descLam).to_comp

theorem computable_decProgData : Computable fun x : BitStr => decProgData G U x :=
  (Prog.ProgD.primrec_dWrapCore (encode U.univ)).to_comp.comp (computable_sampData G)
    (Data.primrec_right.comp Data.primrec_parse).to_comp

theorem computable_ansBound : Computable fun p : BitStr × ℕ => ansBound G p.1 p.2 :=
  ((primrec_poly_eval G.bound).comp
    (Primrec.nat_add.comp Primrec.snd (primrec_descLam.comp Primrec.fst))).to_comp

/-! The seven arguments of `tabOf` are assembled one declaration at a time. Inlining them into
a single term is not a stylistic choice: the tuple is nested four deep and elaborating it in
one go does not terminate within any heartbeat budget worth setting. -/

theorem computable_sampData_fst : Computable fun p : BitStr × ℕ => sampData G p.1 :=
  (computable_sampData G).comp Computable.fst

theorem computable_decProgData_fst : Computable fun p : BitStr × ℕ => decProgData G U p.1 :=
  (computable_decProgData G U).comp Computable.fst

theorem computable_dimOf_fst : Computable fun p : BitStr × ℕ =>
    dimOf (sampData G p.1) (ansBound G p.1 p.2) G.deg p.2 :=
  ((primrec_dimOf_tuple G.deg).to_comp.comp
    (((computable_sampData_fst G).pair Computable.snd).pair (computable_ansBound G))).of_eq
    fun _ => rfl

theorem computable_tabArgs : Computable fun p : BitStr × ℕ =>
    ((sampData G p.1, decProgData G U p.1),
      ((dimOf (sampData G p.1) (ansBound G p.1 p.2) G.deg p.2, ansBound G p.1 p.2),
        (ansBound G p.1 p.2, p.2))) :=
  ((computable_sampData_fst G).pair (computable_decProgData_fst G U)).pair
    (((computable_dimOf_fst G).pair (computable_ansBound G)).pair
      ((computable_ansBound G).pair Computable.snd))

/-- **O2, computability.** -/
theorem tab_computable : Computable fun p : BitStr × ℕ => tab G U p.1 p.2 :=
  ((primrec_tabOf_tuple G.deg).to_comp.comp (computable_tabArgs G U)).of_eq fun _ => rfl

/-! ### The tabulated numbers are the verifier's own

`sampData_eq` and `decProgData_eq` only unfold the two encodings, and hold at every `n`. The
other three — `accOf_iff`, `dimOf_eq`, `margOf_eq` — are the same shape: rewrite the budgeted
run into `CL.Sampler.queryUnder` or `Verifier.accepts_iff_runForD`, which a time bound then
evaluates. Which bound differs, and that is the point of the re-budget. The two sampler runs
take `sampler_timeBound` — `GapCompression.sampler_time` at the string's own parameter, a
bound at *every* index — so `dimOf_eq` and `margOf_eq` carry no hypothesis. `accOf_iff` has
only `IsBounded n` to draw on, and `IsBounded.two_le` supplies the `2 ≤ n` it needs — see the
warning there: at `n = 0, 1` the time clauses say nothing and no budget exists. -/

theorem sampData_eq (x : BitStr) : sampData G x = encode ((G.sampler (descLam x)).prog) := by
  rw [sampData, G.samplerProg_eq]

theorem decProgData_eq (x : BitStr) : decProgData G U x = encode ((Vof G U x).decider.prog) := by
  rw [decProgData, sampData_eq, Prog.ProgD.dWrapCore_eq]
  rfl

/-- The tabulated acceptance test **is** the verifier's acceptance, on an `n`-bounded
verifier. -/
theorem accOf_iff (x : BitStr) (n : ℕ) (hb : (Vof G U x).IsBounded n) (x' y' a b : BitStr) :
    accOf (decProgData G U x) n x' y' a b = true ↔
      (Vof G U x).decider.Accepts n x' y' a b := by
  rw [accOf, decide_eq_true_iff, decProgData_eq,
    ← (Vof G U x).accepts_iff_runForD hb hb.two_le x' y' a b]

/-- The sampler's time bound at the string's own compression parameter, with no hypothesis. -/
theorem sampler_timeBound (x : BitStr) (n : ℕ) :
    (G.sampler (descLam x)).TimeBoundAt n (ansBound G x n) G.deg :=
  G.sampler_time (descLam x) n

/-- **The tabulated dimension is the sampler's, at every string and every level** — `n = 0`
and `n = 1` included, which the `n ^ n` budget could never reach. -/
theorem dimOf_eq (x : BitStr) (n : ℕ) :
    dimOf (sampData G x) (ansBound G x n) G.deg n = (Vof G U x).sampler.dim n := by
  have hS := sampler_timeBound G x n
  rw [dimOf, sampData_eq,
    show Machine.runForD (encode ((G.sampler (descLam x)).prog))
        (encode (n, CL.Sampler.Query.dimension))
        (ansBound G x n * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ G.deg)
      = (G.sampler (descLam x)).queryUnder (ansBound G x n) G.deg n CL.Sampler.Query.dimension
      from rfl,
    (G.sampler (descLam x)).queryUnder_dimension hS]
  simp [SizedEncoding.decode_encode]
  rfl

/-- **The tabulated marginal is the sampler's, at every string and every level.**  The only
remaining hypothesis is the length condition on the point, which is not a boundedness one. -/
theorem margOf_eq (x : BitStr) (n : ℕ) (w : Player) (z : BitStr)
    (hz : z.length = (Vof G U x).sampler.dim n) :
    margOf (sampData G x) (ansBound G x n) G.deg n w z
      = CL.toBits (((Vof G U x).sampler.cl n w).eval
          (CL.ofBits ((Vof G U x).sampler.dim n) z)) := by
  have hS := sampler_timeBound G x n
  rw [margOf, sampData_eq,
    show Machine.runForD (encode ((G.sampler (descLam x)).prog))
        (encode (n, CL.Sampler.Query.marginal w 7 z))
        (ansBound G x n * ((encode (CL.Sampler.Query.marginal w 7 z) : Data).size + 1) ^ G.deg)
      = (G.sampler (descLam x)).queryUnder (ansBound G x n) G.deg n
          (CL.Sampler.Query.marginal w 7 z) from rfl,
    (G.sampler (descLam x)).queryUnder_marginal hS (by norm_num) w z hz]
  simp [SizedEncoding.decode_encode]
  rfl

/-! ## The tabulation matches the verifier, doubled

What remains is the dictionary between the two namings of each alphabet. A `GameData` names
its questions `Fin (nX + 1)` and its answers `Fin (nA + 1)`; the doubled game names them
`Bool × 𝔽₂^{s(n)}` and the bit strings of length at most `T`. `Verifier.tagEquiv` and
`Verifier.answerEquiv` are the two bijections, and `eXof`/`eAof` are them transported across
the arithmetic of `tab`'s two sizes (`tab_nX`, `tab_nA`) — `nX + 1 = 2 ^ (s(n) + 1)`, the
extra bit being the tag.

The two clauses are then separate pieces of work. The `μ` clause (`mu_clause`) is a counting
argument: the tabulated weight of a question pair is the number of points of `𝔽₂^{s(n)}` whose
two tagged marginals land on it, and the total weight is still `2 ^ s(n)`, which is exactly
the quotient `CL.clDist` is — the weight list enumerates `𝔽₂^{s(n)}` once, not the strings of
length `s(n) + 1`. The `D` clause is the acceptance table read back (`acc_mem_iff`), and the
one place where the two notions of game differ has stopped costing anything: a `GameData`
rejects unequal answers to equal questions by construction, and the doubled game puts no
weight there and rejects there too, so `tab_match` is a *total* match and needs nothing of the
decider beyond `n`-boundedness.
-/

theorem tab_nX (x : BitStr) (n : ℕ) :
    (tab G U x n).nX + 1 = 2 ^ ((Vof G U x).sampler.dim n + 1) := by
  show 2 ^ (dimOf (sampData G x) (ansBound G x n) G.deg n + 1) - 1 + 1 = _
  rw [dimOf_eq G U x n]
  exact Nat.succ_pred_eq_of_pos (Nat.two_pow_pos _)

theorem tab_nA (x : BitStr) (n : ℕ) :
    (tab G U x n).nA + 1 = (Verifier.answerList (ansBound G x n)).length := by
  show (Data.bitStrsLE (ansBound G x n)).length - 1 + 1 = _
  rw [Verifier.answerList, List.length_map]
  exact Nat.succ_pred_eq_of_pos (Data.length_bitStrsLE_pos _)

/-- The question relabeling: a tabulated question index is a *tag* and a point of `𝔽₂^{s(n)}`. -/
noncomputable def eXof (x : BitStr) (n : ℕ) :
    Fin ((tab G U x n).nX + 1) ≃ Bool × (Vof G U x).Questions n :=
  (finCongr (tab_nX G U x n)).trans (Verifier.tagEquiv _).symm

/-- The answer relabeling: a tabulated answer index is a bit string of length at most the
answer bound. Only the questions are doubled, so this is unchanged by it. -/
noncomputable def eAof (x : BitStr) (n : ℕ) :
    Fin ((tab G U x n).nA + 1) ≃ Verifier.Answers (ansBound G x n) :=
  (finCongr (tab_nA G U x n)).trans (Verifier.answerEquiv _)

theorem eXof_apply (x : BitStr) (n : ℕ)
    (i : Fin ((tab G U x n).nX + 1)) :
    Verifier.bitsToIdx ((eXof G U x n i).1 :: CL.toBits (eXof G U x n i).2) = (i : ℕ) := by
  rw [eXof, Equiv.trans_apply, Verifier.bitsToIdx_tagEquiv_symm]
  simp

theorem eAof_apply (x : BitStr) (n : ℕ) (k : Fin ((tab G U x n).nA + 1)) :
    (Data.bitStrsLE (ansBound G x n)).idxOf (eAof G U x n k).1 = (k : ℕ) := by
  rw [← Verifier.answerEquiv_symm_val, eAof]
  simp

/-- The dictionary the `μ` clause runs on, with the tag: a tagged marginal lands on the index
`i` exactly when the tag is `i`'s tag and the verifier's own marginal is `i`'s point. -/
theorem marg_idx_eq (x : BitStr) (n : ℕ) (w : Player)
    (tg : Bool) (z : BitStr) (hz : z.length = (Vof G U x).sampler.dim n)
    (i : Fin ((tab G U x n).nX + 1)) :
    Verifier.bitsToIdx (tg :: margOf (sampData G x) (ansBound G x n) G.deg n w z) = (i : ℕ)
      ↔ (tg = (eXof G U x n i).1 ∧
          ((Vof G U x).sampler.cl n w).eval (CL.ofBits ((Vof G U x).sampler.dim n) z)
            = (eXof G U x n i).2) := by
  rw [margOf_eq G U x n w z hz, ← eXof_apply G U x n i,
    Verifier.bitsToIdx_cons_toBits_eq_iff]

/-- **The `μ` clause, doubled.** The tabulated distribution is the sampler's on the block
`(false, ·) × (true, ·)` and zero everywhere else — which is exactly the doubled game's. -/
theorem mu_clause (x : BitStr) (n : ℕ)
    (i j : Fin ((tab G U x n).nX + 1)) :
    (tab G U x n).game.μ i j
      = ((Vof G U x).doubledGame n (ansBound G x n)).μ
          (eXof G U x n i) (eXof G U x n j) := by
  classical
  have hdim : dimOf (sampData G x) (ansBound G x n) G.deg n = (Vof G U x).sampler.dim n := dimOf_eq G U x n
  have hlen : ∀ (w : Player) (z : BitStr), z.length = (Vof G U x).sampler.dim n →
      (margOf (sampData G x) (ansBound G x n) G.deg n w z).length = (Vof G U x).sampler.dim n := by
    intro w z hz
    rw [margOf_eq G U x n w z hz, CL.length_toBits]
  have hmem : ∀ z ∈ Data.bitStrsOfLen (dimOf (sampData G x) (ansBound G x n) G.deg n),
      z.length = (Vof G U x).sampler.dim n := by
    intro z hz
    rw [← hdim]; exact (Data.mem_bitStrsOfLen _ _).1 hz
  have hrange : ∀ (tg : Bool) (w : Player),
      ∀ z ∈ Data.bitStrsOfLen (dimOf (sampData G x) (ansBound G x n) G.deg n),
        Verifier.bitsToIdx (tg :: margOf (sampData G x) (ansBound G x n) G.deg n w z) < (tab G U x n).nX + 1 := by
    intro tg w z hz
    have hlt := Verifier.bitsToIdx_lt (tg :: margOf (sampData G x) (ansBound G x n) G.deg n w z)
    rw [List.length_cons, hlen w z (hmem z hz)] at hlt
    rw [tab_nX G U x n]
    exact hlt
  have htot : (tab G U x n).totalWeight = 2 ^ dimOf (sampData G x) (ansBound G x n) G.deg n :=
    Verifier.totalWeight_weightList _ _ _ _ _ _ (hrange false .alice) (hrange true .bob)
  have hqw : ∀ a b : ℕ, (tab G U x n).questionWeight a b
      = ((Data.bitStrsOfLen (dimOf (sampData G x) (ansBound G x n) G.deg n)).filter fun z =>
          decide (Verifier.bitsToIdx (false :: margOf (sampData G x) (ansBound G x n) G.deg n .alice z) = a
            ∧ Verifier.bitsToIdx (true :: margOf (sampData G x) (ansBound G x n) G.deg n .bob z) = b)).length :=
    fun a b => Verifier.questionWeight_weightList _ _ _ _ _ _ a b
  rw [GameData.game_μ, htot, if_neg (Nat.two_pow_pos _).ne', hqw,
    show ((Vof G U x).doubledGame n (ansBound G x n)).μ
        (eXof G U x n i) (eXof G U x n j)
      = if (eXof G U x n i).1 = false ∧ (eXof G U x n j).1 = true then
          (Vof G U x).sampler.dist n (eXof G U x n i).2 (eXof G U x n j).2 else 0 from rfl]
  by_cases htag : (eXof G U x n i).1 = false ∧ (eXof G U x n j).1 = true
  · rw [if_pos htag]
    have hnum : ((Data.bitStrsOfLen (dimOf (sampData G x) (ansBound G x n) G.deg n)).filter fun z =>
          decide (Verifier.bitsToIdx (false :: margOf (sampData G x) (ansBound G x n) G.deg n .alice z) = (i : ℕ)
            ∧ Verifier.bitsToIdx (true :: margOf (sampData G x) (ansBound G x n) G.deg n .bob z) = (j : ℕ))).length
        = (Finset.univ.filter fun v : (Vof G U x).Questions n =>
            ((Vof G U x).sampler.cl n .alice).eval v = (eXof G U x n i).2
              ∧ ((Vof G U x).sampler.cl n .bob).eval v = (eXof G U x n j).2).card := by
      rw [hdim]
      rw [show ((Data.bitStrsOfLen ((Vof G U x).sampler.dim n)).filter fun z =>
          decide (Verifier.bitsToIdx (false :: margOf (sampData G x) (ansBound G x n) G.deg n .alice z) = (i : ℕ)
            ∧ Verifier.bitsToIdx (true :: margOf (sampData G x) (ansBound G x n) G.deg n .bob z) = (j : ℕ)))
          = ((Data.bitStrsOfLen ((Vof G U x).sampler.dim n)).filter fun z =>
            (fun v : (Vof G U x).Questions n =>
              decide (((Vof G U x).sampler.cl n .alice).eval v = (eXof G U x n i).2
                ∧ ((Vof G U x).sampler.cl n .bob).eval v = (eXof G U x n j).2))
              (CL.ofBits ((Vof G U x).sampler.dim n) z)) from ?_]
      · rw [Verifier.length_filter_bitStrsOfLen (s := (Vof G U x).sampler.dim n)
          (fun v => decide (((Vof G U x).sampler.cl n .alice).eval v = (eXof G U x n i).2
            ∧ ((Vof G U x).sampler.cl n .bob).eval v = (eXof G U x n j).2))]
        congr 1
        exact Finset.filter_congr fun v _ => by simp only [decide_eq_true_eq]
      · refine List.filter_congr fun z hz => ?_
        have hz' : z.length = (Vof G U x).sampler.dim n :=
          (Data.mem_bitStrsOfLen _ _).1 hz
        simp only [decide_eq_decide]
        rw [marg_idx_eq G U x n .alice false z hz' i,
          marg_idx_eq G U x n .bob true z hz' j, htag.1, htag.2]
        simp
    rw [hnum,
      show (Vof G U x).sampler.dist n (eXof G U x n i).2 (eXof G U x n j).2
        = ((Finset.univ.filter fun v : (Vof G U x).Questions n =>
            ((Vof G U x).sampler.cl n .alice).eval v = (eXof G U x n i).2
              ∧ ((Vof G U x).sampler.cl n .bob).eval v = (eXof G U x n j).2).card : ℝ)
          / (Fintype.card ((Vof G U x).Questions n) : ℝ) from rfl]
    congr 1
    rw [hdim]
    simp [Verifier.Questions]
  · rw [if_neg htag]
    have hnil : ((Data.bitStrsOfLen (dimOf (sampData G x) (ansBound G x n) G.deg n)).filter fun z =>
        decide (Verifier.bitsToIdx (false :: margOf (sampData G x) (ansBound G x n) G.deg n .alice z) = (i : ℕ)
          ∧ Verifier.bitsToIdx (true :: margOf (sampData G x) (ansBound G x n) G.deg n .bob z) = (j : ℕ))) = [] := by
      refine List.filter_eq_nil_iff.2 fun z hz => ?_
      simp only [decide_eq_true_eq, not_and]
      intro h1 h2
      exact htag ⟨((marg_idx_eq G U x n .alice false z (hmem z hz) i).1 h1).1.symm,
        ((marg_idx_eq G U x n .bob true z (hmem z hz) j).1 h2).1.symm⟩
    rw [hnil]
    simp

/-- **The acceptance table read back, doubled.** A tuple of indices is in the table exactly
when the tags are Alice's and Bob's *and* the verifier's decider accepts. -/
theorem acc_mem_iff (x : BitStr) (n : ℕ) (hb : (Vof G U x).IsBounded n)
    (i j : Fin ((tab G U x n).nX + 1)) (k l : Fin ((tab G U x n).nA + 1)) :
    ((i : ℕ), (j : ℕ), (k : ℕ), (l : ℕ)) ∈ (tab G U x n).acc
      ↔ ((eXof G U x n i).1 = false ∧ (eXof G U x n j).1 = true ∧
          (Vof G U x).decider.Accepts n (CL.toBits (eXof G U x n i).2)
            (CL.toBits (eXof G U x n j).2) (eAof G U x n k).1 (eAof G U x n l).1) := by
  have hdim : dimOf (sampData G x) (ansBound G x n) G.deg n = (Vof G U x).sampler.dim n := dimOf_eq G U x n
  have hqmem : ∀ (m : Fin ((tab G U x n).nX + 1)),
      CL.toBits (eXof G U x n m).2 ∈ Data.bitStrsOfLen (dimOf (sampData G x) (ansBound G x n) G.deg n) := by
    intro m
    rw [Data.mem_bitStrsOfLen, CL.length_toBits, hdim]
  have hamem : ∀ (m : Fin ((tab G U x n).nA + 1)),
      (eAof G U x n m).1 ∈ Data.bitStrsLE (ansBound G x n) :=
    fun m => (Data.mem_bitStrsLE _ _).2 (eAof G U x n m).2
  rw [show (tab G U x n).acc = Verifier.accListW (dimOf (sampData G x) (ansBound G x n) G.deg n) (ansBound G x n)
      (fun u => Verifier.bitsToIdx (false :: u)) (fun v => Verifier.bitsToIdx (true :: v))
      (accOf (decProgData G U x) n) from rfl, Verifier.mem_accListW_iff]
  constructor
  · rintro ⟨u, hu, v, hv, a, ha, b, hb', hacc, hi, hj, hk, hl⟩
    have hu' : (eXof G U x n i).1 = false ∧ CL.toBits (eXof G U x n i).2 = u :=
      List.cons_eq_cons.mp (Verifier.bitsToIdx_injOn
        (s := (Vof G U x).sampler.dim n + 1) (by simp)
        (by rw [List.length_cons, (Data.mem_bitStrsOfLen _ _).1 hu, hdim])
        (by rw [eXof_apply G U x n i, hi]))
    have hv' : (eXof G U x n j).1 = true ∧ CL.toBits (eXof G U x n j).2 = v :=
      List.cons_eq_cons.mp (Verifier.bitsToIdx_injOn
        (s := (Vof G U x).sampler.dim n + 1) (by simp)
        (by rw [List.length_cons, (Data.mem_bitStrsOfLen _ _).1 hv, hdim])
        (by rw [eXof_apply G U x n j, hj]))
    have ha' : a = (eAof G U x n k).1 := (List.idxOf_inj ha).1 (by rw [← hk, eAof_apply])
    have hb'' : b = (eAof G U x n l).1 := (List.idxOf_inj hb').1 (by rw [← hl, eAof_apply])
    refine ⟨hu'.1, hv'.1, ?_⟩
    rw [hu'.2, hv'.2, ← ha', ← hb'']
    exact (accOf_iff G U x n hb _ _ _ _).1 hacc
  · rintro ⟨ht1, ht2, h⟩
    refine ⟨_, hqmem i, _, hqmem j, _, hamem k, _, hamem l,
      (accOf_iff G U x n hb _ _ _ _).2 h, ?_, ?_,
      (eAof_apply G U x n k).symm, (eAof_apply G U x n l).symm⟩
    · rw [← ht1, eXof_apply G U x n i]
    · rw [← ht2, eXof_apply G U x n j]

/-- **O2, the match — doubled, and with no synchronicity hypothesis.** On an `n`-bounded
verifier the doubled tabulation matches the *doubled* game of `𝒱_n` along `eXof` and `eAof`.
The forced rejections of a `GameData` sit on the diagonal, which the doubled distribution
avoids; and the doubled game rejects off the tag block, which is what the table omits. -/
theorem tab_match (x : BitStr) (n : ℕ) (hb : (Vof G U x).IsBounded n) :
    ∃ (eX : Fin ((tab G U x n).nX + 1) ≃ Bool × (Vof G U x).Questions n)
      (eA : Fin ((tab G U x n).nA + 1) ≃ Verifier.Answers (ansBound G x n)),
      (∀ i j, (tab G U x n).game.μ i j
        = ((Vof G U x).doubledGame n (ansBound G x n)).μ (eX i) (eX j)) ∧
      (∀ i j k l, (tab G U x n).game.D i j k l
        = ((Vof G U x).doubledGame n (ansBound G x n)).D (eX i) (eX j) (eA k) (eA l)) := by
  classical
  refine ⟨eXof G U x n, eAof G U x n, mu_clause G U x n, fun i j k l => ?_⟩
  refine Bool.eq_iff_iff.2 ?_
  rw [GameData.game_D,
    show ((Vof G U x).doubledGame n (ansBound G x n)).D
        (eXof G U x n i) (eXof G U x n j) (eAof G U x n k) (eAof G U x n l)
      = if (eXof G U x n i).1 = false ∧ (eXof G U x n j).1 = true then
          ((Vof G U x).game n (ansBound G x n)).D (eXof G U x n i).2
            (eXof G U x n j).2 (eAof G U x n k) (eAof G U x n l) else false from rfl]
  by_cases hc : i = j ∧ k ≠ l
  · rw [if_pos hc, if_neg (by rw [hc.1]; exact fun h => by simp_all)]
  · rw [if_neg hc, decide_eq_true_iff, acc_mem_iff G U x n hb]
    by_cases ht : (eXof G U x n i).1 = false ∧ (eXof G U x n j).1 = true
    · rw [if_pos ht]
      show _ ↔ (decide ((Vof G U x).decider.Accepts n _ _ _ _) = true)
      rw [decide_eq_true_iff]
      exact ⟨fun h => h.2.2, fun h => ⟨ht.1, ht.2, h⟩⟩
    · rw [if_neg ht]
      simp only [Bool.false_eq_true, iff_false]
      exact fun h => ht ⟨h.1, h.2.1⟩

/-- **O2, the value — doubled, in any model**: the tabulated game has the value of `𝒱_n` in
every value model at *every* `n`-bounded string, with no synchronicity hypothesis. This is
`Halting.exists_sem_of_tab`'s `hval`. -/
theorem tab_val (ω : ValueModel) (x : BitStr) (n : ℕ) (hb : (Vof G U x).IsBounded n) :
    ω.val (tab G U x n).game = (Vof G U x).val ω n (ansBound G x n) := by
  obtain ⟨eX, eA, hμ, hD⟩ := tab_match G U x n hb
  exact Verifier.val_toGame_eq_doubled _ _ _ _ ω eX eA hμ hD

/-- **O2, the value — doubled**: the tabulated game has the quantum value of `𝒱_n` at every
`n`-bounded string. -/
theorem tab_value (x : BitStr) (n : ℕ) (hb : (Vof G U x).IsBounded n) :
    quantumValue (tab G U x n).game = (Vof G U x).valStar n (ansBound G x n) :=
  tab_val G U .tensor x n hb

/-- **The class of value `1` at level `n`, in the value model `ω`**, read on the tabulation: the
strings whose tabulated game at level `n` (`tab`, below) does not have value below `1`. The
larger of the two nested classes of the `coRE` direction (`Cost.compressibility_criterion_nested`,
`planning/mipco-track.md` §3): its complement is what an upper semidecider for the value
recognizes, and it contains `classA` (`classA_subset_classOne`). It is read on the tabulation
directly so that the non-halting conclusion of the criterion needs no boundedness. -/
def classOne (ω : ValueModel) (n : ℕ) : Set BitStr :=
  {x | ¬ ω.val (tab G U x n).game < 1}

theorem mem_classOne_iff {ω : ValueModel} {n : ℕ} {x : BitStr} :
    x ∈ classOne G U ω n ↔ ¬ ω.val (tab G U x n).game < 1 := Iff.rfl

/-- In `classOne` the tabulated game has value exactly `1`. -/
theorem val_tab_eq_one_of_mem_classOne {ω : ValueModel} {n : ℕ} {x : BitStr}
    (h : x ∈ classOne G U ω n) : ω.val (tab G U x n).game = 1 :=
  le_antisymm (ω.le_one _) (not_lt.1 h)

/-- **The perfect-PCC class lies in the class of value `1`** of every model: a perfect PCC
strategy gives `val* = 1`, and every model dominates `val*`. This is the nesting `B₀ ⊆ B₁` of
`Cost.compressibility_criterion_nested`. -/
theorem classA_subset_classOne (ω : ValueModel) (n : ℕ) :
    classA G U n ⊆ classOne G U ω n := by
  intro x hx
  rw [mem_classOne_iff, not_lt, tab_val G U ω x n hx.1]
  exact ((Vof G U x).val_eq_one_of_hasPerfectPCC ω hx.2.2).symm.le

/-- The completeness branch, in the value of `HaltingGameValue`. -/
theorem gameValue_tab_eq_one (x : BitStr) (n : ℕ) (hb : (Vof G U x).IsBounded n)
    (hV : (Vof G U x).HasPerfectPCC n (ansBound G x n)) :
    HaltingGameValue.gameValue (tab G U x n).toGame = 1 := by
  obtain ⟨eX, eA, hμ, hD⟩ := tab_match G U x n hb
  exact Verifier.gameValue_toGame_eq_one_doubled _ _ _ _ eX eA hμ hD hV

end MIPRE.Halting

end

/- MIPRE.Foundations.Halting.Serial -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Reading and writing descriptions, in the ambient model

The two programs that move between a datum and its postorder serialization
(`Data.toBitsPost`, `Halting/Descriptions.lean`):

* `Prog.parseProg`: the stack machine `Data.stackRun` on a bit string, returning the top of the
  final stack (`Data.parse`). The compressor's decider reads the description it was handed with
  it (`Halting/Compressor.lean`).
* `Prog.serProg`: the postorder serialization of a datum, by a loop over a list of pending
  items — a datum still to be written, or a marker for the closing `1` of a pair — accumulating
  the bits in reverse and reversing at the end. The compressor writes its output with it.

Both run in time quadratic in the size of their input: each step copies the remainder of the
work list and the accumulator.
-/

namespace MIPRE.Cost

namespace Data

/-- A pending item of the serializer: a datum to write (`some d`, as `cons nil d`) or the
closing `1` of a pair (`none`, as `nil`). -/
def itemD : Option Data → Data
  | some d => cons nil d
  | none => nil

/-- The bits still to be written for a list of pending items. -/
def serItems : List (Option Data) → BitStr
  | [] => []
  | some d :: r => d.toBitsPost ++ serItems r
  | none :: r => true :: serItems r

/-- The measure of a list of pending items, decreasing along the serializer's loop. -/
def serMeasure : List (Option Data) → ℕ
  | [] => 0
  | some d :: r => 3 * d.size + 1 + serMeasure r
  | none :: r => 1 + serMeasure r

/-- The same measure, on the data of the pending list (for the loop invariant). -/
def serMeasureD : Data → ℕ
  | nil => 0
  | cons nil r => 1 + serMeasureD r
  | cons (cons _ d) r => 3 * d.size + 1 + serMeasureD r

end Data

namespace Prog

open Data

/-! ## The parser -/

/-- Body of `parseProg`, on the state `cons bits stack`: at the end, stop with the top of the
stack (`nil` if empty); on a `0`, push `nil`; on a `1`, pop two entries and push their pair,
leaving a stack with fewer than two entries alone. -/
def parseBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.elim 1 .nil (.var 0)))
      (.elim 0 (.cons (.cons .nil .nil) (.cons (.var 1) (.cons .nil (.var 3))))
        (.elim 5 (.cons (.cons .nil .nil) (.cons (.var 3) (.var 5)))
          (.elim 1 (.cons (.cons .nil .nil) (.cons (.var 5) (.var 7)))
            (.cons (.cons .nil .nil)
              (.cons (.var 7) (.cons (.cons (.var 0) (.var 2)) (.var 1))))))))

/-- `parseProg` on an encoded bit string `x` computes `parse x`. -/
def parseProg : Prog := .let_ (.cons (.var 0) .nil) (.loop parseBody)

theorem parseBody_wellScoped : parseBody.WellScoped 1 := by simp [parseBody, WellScoped]

theorem parseProg_wellScoped : parseProg.WellScoped 1 := by simp [parseProg, WellScoped, parseBody]

theorem parseBody_stop (s : List Data) :
    ∃ t ≤ (list s).size + 20,
      Eval [Data.cons (encode ([] : BitStr)) (list s)] parseBody (Data.cons Data.nil (s.headD Data.nil)) t := by
  cases s with
  | nil =>
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode ([] : BitStr)) (b := list ([] : List Data)) (by simp)
      (Eval.elim_nil (i := 0) (by simp [encode_bitStr_nil])
      (Eval.cons (Eval.nil _) (Eval.elim_nil (i := 1) (by simp) (Eval.nil _))))⟩
    ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  | cons top s' =>
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode ([] : BitStr)) (b := list (top :: s')) (by simp)
      (Eval.elim_nil (i := 0) (by simp [encode_bitStr_nil])
      (Eval.cons (Eval.nil _) (Eval.elim_cons (i := 1) (a := top) (b := list s') (by simp) (Eval.var_of_get (i := 0) (v := top) (by simp)))))⟩
    ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem parseBody_false (x : BitStr) (s : List Data) :
    ∃ t ≤ (encode x : Data).size + (list s).size + 20,
      Eval [Data.cons (encode (false :: x)) (list s)] parseBody
        (Data.cons (Data.cons Data.nil Data.nil) (Data.cons (encode x) (list (stackStep s false)))) t := by
  simp only [stackStep_false, list_cons]
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode (false :: x)) (b := list s) (by simp)
    (Eval.elim_cons (i := 0) (a := Data.nil) (b := encode x) (by simp [encode_bitStr_cons, ofBool])
    (Eval.elim_nil (i := 0) (by simp)
    (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 1) (v := encode x) (by simp)) (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 3) (v := list s) (by simp)))))))⟩
  ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem parseBody_true (x : BitStr) (s : List Data) :
    ∃ t ≤ (encode x : Data).size + (list s).size + 20,
      Eval [Data.cons (encode (true :: x)) (list s)] parseBody
        (Data.cons (Data.cons Data.nil Data.nil) (Data.cons (encode x) (list (stackStep s true)))) t := by
  rcases s with _ | ⟨top, _ | ⟨top2, s''⟩⟩
  · rw [show stackStep [] true = [] by simp [stackStep]]
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode (true :: x)) (b := list ([] : List Data)) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons Data.nil Data.nil) (b := encode x) (by simp [encode_bitStr_cons, ofBool])
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.nil) (by simp)
      (Eval.elim_nil (i := 5) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 3) (v := encode x) (by simp)) (Eval.var_of_get (i := 5) (v := list ([] : List Data)) (by simp)))))))⟩
    ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · rw [show stackStep [top] true = [top] by simp [stackStep]]
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode (true :: x)) (b := list [top]) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons Data.nil Data.nil) (b := encode x) (by simp [encode_bitStr_cons, ofBool])
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.nil) (by simp)
      (Eval.elim_cons (i := 5) (a := top) (b := list ([] : List Data)) (by simp)
      (Eval.elim_nil (i := 1) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 5) (v := encode x) (by simp)) (Eval.var_of_get (i := 7) (v := list [top]) (by simp))))))))⟩
    ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · simp only [stackStep_true_cons_cons, list_cons]
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode (true :: x)) (b := list (top :: top2 :: s'')) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons Data.nil Data.nil) (b := encode x) (by simp [encode_bitStr_cons, ofBool])
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.nil) (by simp)
      (Eval.elim_cons (i := 5) (a := top) (b := list (top2 :: s'')) (by simp)
      (Eval.elim_cons (i := 1) (a := top2) (b := list s'') (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 7) (v := encode x) (by simp)) (Eval.cons (Eval.cons (Eval.var_of_get (i := 0) (v := top2) (by simp)) (Eval.var_of_get (i := 2) (v := top) (by simp))) (Eval.var_of_get (i := 1) (v := list s'') (by simp)))))))))⟩
    ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

/-- The stack size grows by at most two per step. -/
theorem size_list_stackStep (s : List Data) (b : Bool) :
    (list (stackStep s b)).size ≤ (list s).size + 2 := by
  cases b
  · simp only [stackStep_false, list_cons, size_cons, size_nil]; omega
  · rcases s with _ | ⟨top, _ | ⟨top2, s''⟩⟩
    · simp [stackStep]
    · simp [stackStep]
    · simp only [stackStep_true_cons_cons, list_cons, size_cons]; omega

/-- The parsing loop computes the top of the final stack, in time `(|x| + 1) · (S + 21)` for
`S` dominating the sizes along the run. -/
theorem parseLoop_runs (x : BitStr) (s : List Data) (env : Env) (S : ℕ)
    (hS : (encode x : Data).size + (list s).size + 2 * x.length ≤ S) :
    ∃ t ≤ (x.length + 1) * (S + 21),
      Eval (Data.cons (encode x) (list s) :: env) (.loop parseBody) ((stackRun x s).headD Data.nil) t := by
  induction x generalizing s with
  | nil =>
    obtain ⟨t, ht, hrun⟩ := parseBody_stop s
    have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun parseBody_wellScoped env)
    refine ⟨t + 1, ?_, by simpa using hstop⟩
    simp only [List.length_nil, encode_bitStr_nil, Data.size_nil] at hS ⊢
    omega
  | cons b x ih =>
    have hS' : (encode x : Data).size + (list (stackStep s b)).size + 2 * x.length ≤ S := by
      have := size_list_stackStep s b
      simp only [encode_bitStr_cons, Data.size_cons, List.length_cons] at hS
      have := size_pos (ofBool b)
      omega
    obtain ⟨t', ht', hrun'⟩ := ih (stackStep s b) hS'
    have h2 : (x.length + 1 + 1) * (S + 21) = (x.length + 1) * (S + 21) + (S + 21) := Nat.succ_mul _ _
    cases b
    · obtain ⟨t, ht, hrun⟩ := parseBody_false x s
      refine ⟨t + t' + 1, ?_, ?_⟩
      · simp only [encode_bitStr_cons, Data.size_cons, List.length_cons] at hS ⊢; omega
      · exact Eval.loop_step (Eval.append_of_wellScoped hrun parseBody_wellScoped env) hrun'
    · obtain ⟨t, ht, hrun⟩ := parseBody_true x s
      refine ⟨t + t' + 1, ?_, ?_⟩
      · simp only [encode_bitStr_cons, Data.size_cons, List.length_cons] at hS ⊢; omega
      · exact Eval.loop_step (Eval.append_of_wellScoped hrun parseBody_wellScoped env) hrun'

/-- `parseProg` reads a serialization back. -/
theorem parseProg_runs (x : BitStr) :
    ∃ t ≤ (x.length + 2) * ((encode x : Data).size + 2 * x.length + 25),
      parseProg.Runs (encode x) (parse x) t := by
  obtain ⟨t, ht, hrun⟩ := parseLoop_runs x [] [encode x] ((encode x : Data).size + 2 * x.length + 1)
    (by simp only [list_nil, Data.size_nil]; omega)
  have hpre := Eval.cons (Eval.var_of_get (env := [encode x]) (i := 0) (v := encode x) (by simp))
    (Eval.nil [encode x])
  refine ⟨_, ?_, Eval.let_ hpre (by simpa [parse] using hrun)⟩
  have h2 : (x.length + 2) * ((encode x : Data).size + 2 * x.length + 25) =
      (x.length + 1) * ((encode x : Data).size + 2 * x.length + 25) +
        ((encode x : Data).size + 2 * x.length + 25) := Nat.succ_mul _ _
  have h3 : (x.length + 1) * ((encode x : Data).size + 2 * x.length + 1 + 21) ≤
      (x.length + 1) * ((encode x : Data).size + 2 * x.length + 25) :=
    Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## The serializer -/

/-- Body of `serProg`, on the state `cons pending acc`: at the end, stop with `acc`; a marker
writes a `1`; the datum `nil` writes a `0`; a pair `cons a b` schedules `a`, `b` and a marker. -/
def serBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.var 1))
      (.elim 0 (.cons (.cons .nil .nil) (.cons (.var 1) (.cons (.cons .nil .nil) (.var 3))))
        (.elim 1 (.cons (.cons .nil .nil) (.cons (.var 3) (.cons .nil (.var 5))))
          (.cons (.cons .nil .nil)
            (.cons (.cons (.cons .nil (.var 0)) (.cons (.cons .nil (.var 1)) (.cons .nil (.var 5))))
              (.var 7))))))

/-- `serProg` on `d` computes `encode d.toBitsPost`. -/
def serProg : Prog :=
  .let_ (.cons (.cons (.cons .nil (.var 0)) .nil) .nil) (.let_ (.loop serBody) revProg)

theorem serBody_wellScoped : serBody.WellScoped 1 := by simp [serBody, WellScoped]

theorem serProg_wellScoped : serProg.WellScoped 1 := by
  simp [serProg, WellScoped, serBody, revProg, revOntoProg, revOntoBody]

theorem serBody_stop (acc : BitStr) :
    ∃ t ≤ (encode acc : Data).size + 20,
      Eval [Data.cons (list ([] : List Data)) (encode acc)] serBody (Data.cons Data.nil (encode acc)) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := list ([] : List Data)) (b := encode acc) (by simp)
    (Eval.elim_nil (i := 0) (by simp)
    (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := encode acc) (by simp))))⟩
  ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem serBody_marker (rest : List Data) (acc : BitStr) :
    ∃ t ≤ (list rest).size + (encode acc : Data).size + 20,
      Eval [Data.cons (list (Data.nil :: rest)) (encode acc)] serBody
        (Data.cons (Data.cons Data.nil Data.nil) (Data.cons (list rest) (encode (true :: acc)))) t := by
  simp only [encode_bitStr_cons, ofBool, list_cons]
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := list (Data.nil :: rest)) (b := encode acc) (by simp)
    (Eval.elim_cons (i := 0) (a := Data.nil) (b := list rest) (by simp)
    (Eval.elim_nil (i := 0) (by simp)
    (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 1) (v := list rest) (by simp)) (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.var_of_get (i := 3) (v := encode acc) (by simp)))))))⟩
  ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem serBody_datanil (rest : List Data) (acc : BitStr) :
    ∃ t ≤ (list rest).size + (encode acc : Data).size + 20,
      Eval [Data.cons (list (Data.cons Data.nil Data.nil :: rest)) (encode acc)] serBody
        (Data.cons (Data.cons Data.nil Data.nil) (Data.cons (list rest) (encode (false :: acc)))) t := by
  simp only [encode_bitStr_cons, ofBool, list_cons]
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := list (Data.cons Data.nil Data.nil :: rest)) (b := encode acc) (by simp)
    (Eval.elim_cons (i := 0) (a := Data.cons Data.nil Data.nil) (b := list rest) (by simp)
    (Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.nil) (by simp)
    (Eval.elim_nil (i := 1) (by simp)
    (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 3) (v := list rest) (by simp)) (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 5) (v := encode acc) (by simp))))))))⟩
  ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem serBody_datacons (a b : Data) (rest : List Data) (acc : BitStr) :
    ∃ t ≤ a.size + b.size + (list rest).size + (encode acc : Data).size + 30,
      Eval [Data.cons (list (Data.cons Data.nil (Data.cons a b) :: rest)) (encode acc)] serBody
        (Data.cons (Data.cons Data.nil Data.nil)
          (Data.cons (list (Data.cons Data.nil a :: Data.cons Data.nil b :: Data.nil :: rest))
            (encode acc))) t := by
  simp only [list_cons]
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := list (Data.cons Data.nil (Data.cons a b) :: rest)) (b := encode acc) (by simp)
    (Eval.elim_cons (i := 0) (a := Data.cons Data.nil (Data.cons a b)) (b := list rest) (by simp)
    (Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.cons a b) (by simp)
    (Eval.elim_cons (i := 1) (a := a) (b := b) (by simp)
    (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.cons (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 0) (v := a) (by simp))) (Eval.cons (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := b) (by simp))) (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 5) (v := list rest) (by simp))))) (Eval.var_of_get (i := 7) (v := encode acc) (by simp)))))))⟩
  ((try simp only [Data.list_cons, Data.list_nil, Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

/-- The serializer's loop, by the invariant "`acc.reverse ++ serItems items` is the target",
with the measure `serMeasure` and the size bound `S₀`. -/
theorem serLoop_runs (d : Data) (env : Env) :
    ∃ t ≤ (3 * d.size + 2) * (16 * d.size + 42),
      Eval (Data.cons (list [itemD (some d)]) (encode ([] : BitStr)) :: env) (.loop serBody)
        (encode d.toBitsPost.reverse) t := by
  set S₀ := d.size + 6 + 5 * (3 * d.size + 1) with hS₀
  -- the invariant
  let I : Data → Prop := fun st => ∃ (items : List (Option Data)) (acc : BitStr),
    st = Data.cons (list (items.map itemD)) (encode acc) ∧
    acc.reverse ++ serItems items = d.toBitsPost ∧ st.size + 5 * serMeasure items ≤ S₀
  let μ : Data → ℕ := fun st => serMeasureD st.left
  have key := Eval.loop_of_invariant serBody_wellScoped env I μ
    (fun r => r = encode d.toBitsPost.reverse) (S₀ + 30) ?_
    (Data.cons (list [itemD (some d)]) (encode ([] : BitStr))) ?_
  · obtain ⟨r, t, ht, hr, hrun⟩ := key
    subst hr
    refine ⟨t, ?_, hrun⟩
    refine ht.trans ?_
    simp only [μ, Data.left_cons, list_cons, list_nil, itemD, serMeasureD, Data.size_nil, hS₀]
    nlinarith
  · -- the body
    rintro st ⟨items, acc, rfl, hacc, hsize⟩
    rcases items with _ | ⟨it, rest⟩
    · -- done
      left
      obtain ⟨t, ht, hrun⟩ := serBody_stop acc
      refine ⟨encode acc, t, ?_, hrun, ?_⟩
      · simp only [List.map_nil, list_nil, Data.size_cons, Data.size_nil] at hsize ⊢; omega
      · simp only [serItems, List.append_nil] at hacc
        rw [← hacc, List.reverse_reverse]
    · right
      rcases it with _ | d'
      · -- marker
        obtain ⟨t, ht, hrun⟩ := serBody_marker (rest.map itemD) acc
        refine ⟨_, _, _, t, ?_, hrun, ⟨rest, true :: acc, rfl, ?_, ?_⟩, ?_⟩
        · simp only [List.map_cons, itemD, list_cons, Data.size_cons, Data.size_nil] at hsize; omega
        · simpa [serItems, List.reverse_cons] using hacc
        · simp only [List.map_cons, itemD, list_cons, Data.size_cons, Data.size_nil, serMeasure,
            encode_bitStr_cons, ofBool] at hsize ⊢
          omega
        · simp [μ, List.map_cons, itemD, serMeasureD]
      · rcases d' with _ | ⟨a, b⟩
        · -- the datum `nil`
          obtain ⟨t, ht, hrun⟩ := serBody_datanil (rest.map itemD) acc
          refine ⟨_, _, _, t, ?_, by simpa [itemD] using hrun, ⟨rest, false :: acc, rfl, ?_, ?_⟩, ?_⟩
          · simp only [List.map_cons, itemD, list_cons, Data.size_cons, Data.size_nil] at hsize; omega
          · simpa [serItems, toBitsPost, List.reverse_cons] using hacc
          · simp only [List.map_cons, itemD, list_cons, Data.size_cons, Data.size_nil, serMeasure,
              encode_bitStr_cons, ofBool] at hsize ⊢
            omega
          · simp [μ, List.map_cons, itemD, serMeasureD]
        · -- a pair
          obtain ⟨t, ht, hrun⟩ := serBody_datacons a b (rest.map itemD) acc
          refine ⟨_, _, _, t, ?_, by simpa [itemD] using hrun,
            ⟨some a :: some b :: none :: rest, acc, by simp [itemD], ?_, ?_⟩, ?_⟩
          · simp only [List.map_cons, itemD, list_cons, Data.size_cons, Data.size_nil] at hsize; omega
          · simpa [serItems, toBitsPost, List.append_assoc] using hacc
          · simp only [List.map_cons, itemD, list_cons, Data.size_cons, Data.size_nil, serMeasure]
              at hsize ⊢
            omega
          · simp [μ, List.map_cons, itemD, serMeasureD]; omega
  · -- the initial state
    refine ⟨[some d], [], rfl, by simp [serItems], ?_⟩
    simp only [List.map_cons, List.map_nil, itemD, list_cons, list_nil, Data.size_cons, Data.size_nil,
      serMeasure, encode_bitStr_nil, hS₀]
    omega

/-- `serProg` writes the postorder serialization. -/
theorem serProg_runs (d : Data) :
    ∃ t ≤ (3 * d.size + 2) * (16 * d.size + 42) + (d.size + 2) * (5 * d.size + 30),
      serProg.Runs d (encode d.toBitsPost) t := by
  obtain ⟨t₁, ht₁, h₁⟩ := serLoop_runs d [d]
  have hpre := Eval.cons (Eval.cons (Eval.cons (Eval.nil [d])
    (Eval.var_of_get (env := [d]) (i := 0) (v := d) (by simp))) (Eval.nil [d])) (Eval.nil [d])
  obtain ⟨t₂, ht₂, h₂⟩ := revProg_runs (d.toBitsPost.reverse.map ofBool)
  have h₂' : Eval [encode d.toBitsPost.reverse,
      Data.cons (Data.cons (Data.cons Data.nil d) Data.nil) Data.nil, d] revProg
      (encode d.toBitsPost) t₂ := by
    have := Eval.append_of_wellScoped h₂ revProg_wellScoped
      [Data.cons (Data.cons (Data.cons Data.nil d) Data.nil) Data.nil, d]
    rw [encode_bitStr_eq_list, encode_bitStr_eq_list]
    simpa [List.map_reverse] using this
  have h₁' : Eval [Data.cons (Data.cons (Data.cons Data.nil d) Data.nil) Data.nil, d] (.loop serBody)
      (encode d.toBitsPost.reverse) t₁ := by
    simpa [itemD, encode_bitStr_nil] using h₁
  refine ⟨_, ?_, Eval.let_ hpre (Eval.let_ h₁' h₂')⟩
  have hlen : d.toBitsPost.reverse.length = d.size := by simp
  have hsz : (encode d.toBitsPost.reverse : Data).size ≤ 4 * d.size + 1 := by
    have := esize_bitStr_le d.toBitsPost.reverse
    rw [hlen] at this; exact this
  have hB : t₂ ≤ (d.size + 2) * (4 * d.size + 14) := by
    refine ht₂.trans ?_
    rw [← encode_bitStr_eq_list, List.length_map, hlen]
    exact Nat.mul_le_mul_left _ (by omega)
  nlinarith
end Prog

end MIPRE.Cost

end

/- MIPRE.Foundations.Halting.Semidecide -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Semideciders on encoded values, not only on bit strings

`MIPRE.Cost.exists_semidecider` turns a recursively enumerable predicate on *bit strings* into
a program of the ambient model halting on `encode x` exactly when the predicate holds. The
obligation `MIPRE.Halting.Obligations.sem_spec` needs it on *pairs*: a program halting on
`encode (x, n)` exactly off the class `B` at level `n`. The difference is not cosmetic —
`encode (x, n)` is `cons (encode x) (encode n)`, which is not the encoding of any bit string —
and it cannot be arranged by choosing the predicate, since the criterion consumes the
equivalence in both directions.

`exists_semidecider_of_decode` closes the gap once and for all, for every type whose
`SizedEncoding` can be decoded primitive recursively: prefix the bit-string semidecider with
`Prog.serProg`, the program that writes the postorder serialization of its input
(`Halting/Serial.lean`). Serialization and `Data.parse` invert each other
(`Data.parse_toBitsPost`), so the composite halts on `encode a` exactly when the bit-string
semidecider halts on the serialization of `encode a`, which is where the predicate is read
back. `exists_semidecider_prod_nat` is the instance the obligation asks for, and
`primrec_decode_prod_nat` the decoding it needs.

The route through a serialization rather than a direct encoding is what keeps the
`ToPartrec` translation of `Cost/Semidecide.lean` untouched: a `ToPartrec` code cannot see
trailing zeros of its input list, which is why that file exists in the shape it does, and
nothing here re-enters that argument.
-/

namespace MIPRE.Cost

/-! ## Decoding a pair of a bit string and a number -/

/-- The decoding of a pair out of a `cons`, spelled out. -/
theorem Data.decode_prod_cons {α β : Type*} [SizedEncoding α] [SizedEncoding β] (a b : Data) :
    (decode (Data.cons a b) : Option (α × β)) =
      match (decode a : Option α), (decode b : Option β) with
      | some x, some y => some (x, y)
      | _, _ => none := rfl

/-- The decoding of `BitStr × ℕ` out of data is primitive recursive: a pair is a `cons`, and its
two components decode by `Data.primrec_decode_bitStr` and `Data.primrec_decode_nat`. -/
theorem Data.primrec_decode_prod_nat :
    Primrec fun d : Data => (decode d : Option (BitStr × ℕ)) := by
  have hinner : Primrec₂ fun (p : Data × Data × Data) (x : BitStr) =>
      (decode p.2.2 : Option ℕ).map fun n => (x, n) :=
    Primrec.option_map
      (Data.primrec_decode_nat.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  have hh : Primrec fun p : Data × Data × Data =>
      (decode p.2.1 : Option BitStr).bind fun x =>
        (decode p.2.2 : Option ℕ).map fun n => (x, n) :=
    Primrec.option_bind (Data.primrec_decode_bitStr.comp (Primrec.fst.comp Primrec.snd)) hinner
  refine (Data.primrec_ite_nil (f := fun d : Data => d)
    (g := fun _ : Data => (none : Option (BitStr × ℕ)))
    (h := fun _ a b => (decode a : Option BitStr).bind fun x =>
      (decode b : Option ℕ).map fun n => (x, n))
    Primrec.id (Primrec.const none) hh).of_eq fun d => ?_
  cases d with
  | nil => rfl
  | cons a b =>
    rw [if_neg (show Data.cons a b ≠ Data.nil by simp), Data.decode_prod_cons,
      Data.left_cons, Data.right_cons]
    rcases ha : (decode a : Option BitStr) with _ | x
    · rfl
    · rcases hb : (decode b : Option ℕ) with _ | n <;> rfl

/-! ## The semidecider -/

/-- **Recursively enumerable predicates on encoded values are halting sets.** For a type whose
encoding decodes primitive recursively and an r.e. predicate `p` on it, a well-scoped program
halting on `encode a` exactly when `p a`: `Cost.exists_semidecider` with the input serialized
by `Prog.serProg` first. -/
theorem exists_semidecider_of_decode {α : Type*} [SizedEncoding α] [Primcodable α] [Inhabited α]
    (hdec : Primrec fun d : Data => (decode d : Option α))
    {p : α → Prop} (hp : REPred p) :
    ∃ S : Prog, S.WellScoped 1 ∧ ∀ a : α, Halts S (encode a) ↔ p a := by
  -- the predicate on bit strings: parse the string, decode it, fall back on `default`
  have hg : Computable fun y : BitStr => ((decode (Data.parse y) : Option α)).getD default :=
    (Primrec.option_getD.comp (hdec.comp Data.primrec_parse) (Primrec.const default)).to_comp
  have hre : REPred fun y : BitStr => p (((decode (Data.parse y) : Option α)).getD default) :=
    Partrec.comp hp hg
  obtain ⟨S', hws, hS'⟩ := exists_semidecider hre
  refine ⟨.let_ Prog.serProg S', ⟨Prog.serProg_wellScoped, hws.mono (by omega) _⟩, fun a => ?_⟩
  obtain ⟨s, -, hpre⟩ := Prog.serProg_runs (encode a)
  have hq : ((decode (Data.parse ((encode a : Data).toBitsPost)) : Option α)).getD default = a := by
    rw [Data.parse_toBitsPost, SizedEncoding.decode_encode]
    rfl
  have key : Halts (.let_ Prog.serProg S') (encode a) ↔
      Halts S' (encode ((encode a : Data).toBitsPost)) := by
    constructor
    · rintro ⟨r, t, h⟩
      cases h with
      | let_ h₁ h₂ =>
        obtain ⟨rfl, -⟩ := h₁.deterministic hpre
        exact ⟨r, _, Eval.of_append_of_wellScoped (env := [_]) (extra := [_]) h₂ hws⟩
    · rintro ⟨r, t, h⟩
      exact ⟨r, _, Eval.let_ hpre (Eval.append_of_wellScoped h hws _)⟩
  rw [key, hS', hq]

/-- The instance obligation **O3** asks for: an r.e. predicate on `(string, level)` pairs is
the halting set of a well-scoped program on `encode (x, n)`. -/
theorem exists_semidecider_prod_nat {p : BitStr → ℕ → Prop} (hp : REPred fun q : BitStr × ℕ =>
    p q.1 q.2) :
    ∃ S : Prog, S.WellScoped 1 ∧ ∀ (x : BitStr) (n : ℕ), Halts S (encode (x, n)) ↔ p x n :=
  let ⟨S, hws, hS⟩ := exists_semidecider_of_decode Data.primrec_decode_prod_nat hp
  ⟨S, hws, fun x n => hS (x, n)⟩

end MIPRE.Cost

end

/- MIPRE.Foundations.Halting.Semidecider -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The semidecider of the halting reduction (obligation O3)

Obligation O3 of the halting reduction (`Halting/Reduction.lean`) asks for a closed program
halting on `encode (x, n)` exactly when the string `x` lies outside the class `B` at level
`n`. By
`Verifier.not_inClassB_iff` that is a disjunction of three `Σ₁` statements — the verifier `x`
denotes is not `n`-bounded, or its decider accepts some answer longer than the answer bound,
or its `n`-th game has value more than `1/2` — and the obligation is an *equivalence*, so all
three have to be recognized exactly.

The second disjunct is the tabulation's, and is O2's to supply: with a computable game
description whose value is that of `𝒱_n`, `lem:value-lower-approx`
(`MIPRE.ValueApprox.rePred_lt_quantumValue`) enumerates the strategies. The first is proved
here, and it is the part of O3 that O2 does not contain:

* `Verifier.BoundViolation` is a witness that `λ`-boundedness fails: an index and one input of
  the sampler or the decider at that index. The index is carried as a *datum*, not a number,
  so that the encoding `encode m` under which `Decider.TimeBoundAt` reads its input is
  primitive recursive in the witness (`Data.encode_natOf`); every index arises this way
  (`Data.natOf_encode`), so nothing is lost.
* `Verifier.not_isBounded_iff_exists` is the characterization: `λ`-boundedness fails exactly
  when some witness works. Each clause of `def:lambda-bounded` is a `∀`, over indices and over
  inputs, so its negation is a search — and what makes the search effective is that
  `Prog.HaltsWithin` is decidable (`Halting/CostBudget.lean`), which needs the *cost* of a run
  and not only its length.
* `Verifier.rePred_not_isBounded`: hence, **for a computably presented family of verifiers
  (`Verifier.ComputablyPresented`), the boundedness violation is recursively enumerable**.
* `Verifier.rePred_not_rejectsLong`: the acceptance of a long answer is recursively enumerable
  too, by the same pattern with a simpler witness — the tuple and a step budget — and one
  budgeted run of the decider (`Machine.runForD`).
* `Halting.exists_sem_of_tab` merges the three disjuncts (`REPred.or`, by `Partrec.merge'`) and
  hands the result to `Cost.exists_semidecider_prod_nat`, which is `Cost.exists_semidecider`
  on pair-encoded inputs. Out comes `sem`, `sem_closed` and `sem_spec`.

## What was assumed, and what discharged it

`exists_sem_of_tab` takes the tabulation and the presentation of the family as hypotheses.
Both are O2's: a `GameData` for `𝒱_n` cannot be computed without the sampler's dimension and
the two programs. Stating them rather than proving them keeps the mathematical content here —
that the *violation* of a `∀`-clause over an infinite index set is enumerable — independent of
how the tabulation is built. Both are now supplied: `Halting.computablyPresented_Vof` at the
end of this file, and `Halting.tab_value` in `Halting/Instantiation.lean`, so that
**`Halting.exists_sem` takes no hypotheses**; `halting_reduction` (`Halting/Reduction.lean`,
below this file in the import order) applies it directly, and `Obligations` has no O3 field.

Two things found in the writing, both recorded in `planning/h4-assembly.md`, and both since
discharged — by different repairs. The findings are kept because they say where the seams
were:

1. **O3 is not "O2 plus a disjunction"**, as the plan and `Obligations`' docstring said. The
   hypothesis `hval` below asks the tabulation to have the value of `𝒱_n` for every
   `n`-bounded verifier, and the match as it then stood gave that only for a verifier
   *synchronous* at `n` — because a `GameData` describes a synchronous game by construction
   (`MIPRE.Verifier.isSynchronousAt_of_game_matches`). Membership in `B` does not carry
   synchronicity, so the equivalence `sem_spec` demands was not available. Three ways out were
   on the record; the one taken is the doubled question set of `Foundations/GameDouble.lean`.
   `MIPRE.Halting.tab_match` now matches `(Vof G U x).doubledGame`, whose distribution puts no
   weight on the diagonal a `GameData` vetoes, and `MIPRE.Halting.tab_value` is `hval` on the
   nose — the equality, in both directions, at every `n`-bounded string.
2. `Primrec fun n : ℕ => (encode n : Data)` — natural numbers encode in binary (`Nat.bits`) —
   was missing and is a prerequisite of `ComputablyPresented` for the verifier a string
   denotes, hence of O2's tabulation too. It is now `MIPRE.Cost.Data.primrec_encode_nat`. The
   witness trick above is what kept *this* file from needing it in the first place.
-/

namespace MIPRE

open Cost
open HaltingGameValue (GameData)

/-! ## Two closure properties of recursively enumerable predicates -/

/-- **A union of two r.e. predicates is r.e.**, by dovetailing (`Partrec.merge'`). Mathlib has
the dovetailing but not this corollary of it. -/
theorem REPred.or {α : Type*} [Primcodable α] {p q : α → Prop} (hp : REPred p) (hq : REPred q) :
    REPred fun a => p a ∨ q a := by
  obtain ⟨k, hk, H⟩ := Partrec.merge' hp hq
  refine hk.dom_re.of_eq fun a => ?_
  rw [(H a).2]
  exact or_congr ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩
    ⟨fun ⟨h, _⟩ => h, fun h => ⟨h, trivial⟩⟩

/-- **A `Σ₁` predicate is r.e.**: an unbounded search for a witness passing a computable test.
`MIPRE.ValueApprox.REPred.of_primrecRel_exists` is the same statement for a primitive recursive
test; the tests here are only computable, the dimension of a compressed sampler being read off
a run of its program. -/
theorem REPred.of_computable_exists {α β : Type*} [Primcodable α] [Primcodable β]
    [Inhabited β] {test : α → β → Bool} (h : Computable fun q : α × β => test q.1 q.2) :
    REPred fun a => ∃ b, test a b = true := by
  have hdefault : Computable fun n : ℕ => ((Encodable.decode n : Option β).getD default) :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const default)).to_comp
  have hq : Computable fun x : α × ℕ =>
      test x.1 ((Encodable.decode x.2 : Option β).getD default) :=
    h.comp (Computable.fst.pair (hdefault.comp Computable.snd))
  have hpart : Partrec fun a : α => Nat.rfind fun n =>
      (Part.some (test a ((Encodable.decode n : Option β).getD default)) : Part Bool) :=
    Partrec.rfind hq.partrec
  refine hpart.dom_re.of_eq fun a => ?_
  refine (Nat.rfind_dom' (p := fun n =>
    (Part.some (test a ((Encodable.decode n : Option β).getD default)) : Part Bool))).trans ?_
  constructor
  · rintro ⟨n, hn, _⟩
    exact ⟨_, (Part.mem_some_iff.1 hn).symm⟩
  · rintro ⟨b, hb⟩
    refine ⟨Encodable.encode b, Part.mem_some_iff.2 ?_, fun _ => trivial⟩
    rw [Encodable.encodek, Option.getD_some, hb]

/-! ## The boundedness violation -/

/-- `≤` on naturals as a primitive recursive `Bool`-valued function. `Primrec.nat_le` is a
`PrimrecRel`, which hides the `Decidable` instance behind an existential and so does not
compose with `Computable` arguments; this is the same fact in usable form. -/
theorem Cost.primrec_natLeB : Primrec fun p : ℕ × ℕ => decide (p.1 ≤ p.2) := by
  obtain ⟨_, h⟩ := Primrec.nat_le
  exact h.of_eq fun p => by rw [Bool.eq_iff_iff]; simp

/-- Equality on `Option Data` as a primitive recursive `Bool`-valued function, extracted from
`Primrec.eq` the way `primrec_natLeB` extracts `Primrec.nat_le`. -/
theorem Cost.primrec_optionDataEqB :
    Primrec fun p : Option Data × Option Data => decide (p.1 = p.2) := by
  obtain ⟨_, h⟩ := (Primrec.eq : PrimrecRel fun a b : Option Data => a = b)
  exact h.of_eq fun p => by rw [Bool.eq_iff_iff]; simp

namespace Verifier

/-- A family of verifiers is **computably presented** when the two programs of `V a` and the
dimension of its sampler are computable in `a` — the programs as the data that encode them,
which is the form every computability statement of the ambient model takes.

This is what a computable tabulation of the games of the family needs anyway
(`MIPRE.Halting.tab_computable`): the question weights come from running the
sampler over `𝔽₂^{s(n)}`, so `s(n)` has to be computed before anything else can be. -/
structure ComputablyPresented {α : Type*} [Primcodable α] {ℓ : ℕ} (V : α → Verifier ℓ) :
    Prop where
  /-- The sampler's program, as data. -/
  samplerProg : Computable fun a : α => (encode (V a).sampler.prog : Data)
  /-- The decider's program, as data. -/
  deciderProg : Computable fun a : α => (encode (V a).decider.prog : Data)
  /-- The dimension `s(n)` of the sampler's ambient space, uniformly in `a` and `n`. -/
  dim : Computable fun q : α × ℕ => (V q.1).sampler.dim q.2

section

variable {ℓ : ℕ} (V : Verifier ℓ)

/-- The budget the time bounds of `def:lambda-bounded` allow at index `m` on the input `d`:
`m ^ λ · (|d| + 1) ^ λ`, read off the shape of `Decider.TimeBoundAt`. -/
def boundBudget (lam m : ℕ) (d : Data) : ℕ := m ^ lam * (d.size + 1) ^ lam

/-- **A witness that `λ`-boundedness fails.** The index at which a clause of
`def:lambda-bounded` breaks is carried as a datum `w.1` — read as the number `Data.natOf w.1`,
so that the encoding `encode (Data.natOf w.1)` the two time bounds prepend to their input is
`Data.normBin w.1`, primitive recursive in the witness — and `w.2` is an input of the sampler
or of the decider at that index on which the time bound fails. -/
def BoundViolation (lam : ℕ) (w : Data × Data) : Prop :=
  ¬ V.size ≤ lam ∨
    (2 ≤ Data.natOf w.1 ∧
      (¬ V.sampler.dim (Data.natOf w.1) ≤ Data.natOf w.1 ^ lam ∨
        ¬ HaltsWithin V.sampler.prog (.cons (encode (Data.natOf w.1)) w.2)
            (boundBudget lam (Data.natOf w.1) w.2) ∨
        ¬ HaltsWithin V.decider.prog (.cons (encode (Data.natOf w.1)) w.2)
            (boundBudget lam (Data.natOf w.1) w.2)))

/-- The witness test, as a `Bool`: every clause of `BoundViolation` is decidable, the two time
bounds by `Machine.haltsWithinB` (`Halting/CostBudget.lean`). -/
def boundViolationB (lam : ℕ) (w : Data × Data) : Bool :=
  !decide (V.size ≤ lam) ||
    (decide (2 ≤ Data.natOf w.1) &&
      (!decide (V.sampler.dim (Data.natOf w.1) ≤ Data.natOf w.1 ^ lam) ||
        !Machine.haltsWithinB (encode V.sampler.prog)
            (.cons (encode (Data.natOf w.1)) w.2) (boundBudget lam (Data.natOf w.1) w.2) ||
        !Machine.haltsWithinB (encode V.decider.prog)
            (.cons (encode (Data.natOf w.1)) w.2) (boundBudget lam (Data.natOf w.1) w.2)))

theorem boundViolationB_iff (lam : ℕ) (w : Data × Data) :
    V.boundViolationB lam w = true ↔ V.BoundViolation lam w := by
  have key : ∀ (p : Prog) (x : Data) (k : ℕ),
      (Machine.haltsWithinB (encode p) x k = false) ↔ ¬ HaltsWithin p x k := fun p x k => by
    rw [← Machine.haltsWithinB_iff, Bool.not_eq_true]
  simp only [boundViolationB, BoundViolation, Bool.or_eq_true, Bool.and_eq_true,
    Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, key, or_assoc]

/-- **`λ`-boundedness fails exactly when some witness works.** Each clause of
`def:lambda-bounded` is a universal statement — over indices, and over the inputs of the two
programs — so its negation is a search, and `BoundViolation` is what the search looks for. -/
theorem not_isBounded_iff_exists (lam : ℕ) :
    ¬ V.IsBounded lam ↔ ∃ w : Data × Data, V.BoundViolation lam w := by
  constructor
  · intro h
    by_cases hsize : V.size ≤ lam
    · have hmain : ¬ ∀ m, 2 ≤ m → V.sampler.dim m ≤ m ^ lam ∧
          V.sampler.TimeBoundAt m (m ^ lam) lam ∧
          V.decider.TimeBoundAt m (m ^ lam) lam := fun hm => h ⟨hm, hsize⟩
      obtain ⟨m, hm⟩ := not_forall.1 hmain
      have hm2 : 2 ≤ m := by
        by_contra hc
        exact hm fun h2 => absurd h2 hc
      have hbad : ¬ (V.sampler.dim m ≤ m ^ lam ∧ V.sampler.TimeBoundAt m (m ^ lam) lam ∧
          V.decider.TimeBoundAt m (m ^ lam) lam) := fun hb => hm fun _ => hb
      by_cases hd : V.sampler.dim m ≤ m ^ lam
      · by_cases hS : V.sampler.TimeBoundAt m (m ^ lam) lam
        · have hD : ¬ V.decider.TimeBoundAt m (m ^ lam) lam := fun hD => hbad ⟨hd, hS, hD⟩
          obtain ⟨d, hdd⟩ := not_forall.1 hD
          refine ⟨(encode m, d), Or.inr ?_⟩
          rw [Data.natOf_encode]
          exact ⟨hm2, Or.inr (Or.inr hdd)⟩
        · obtain ⟨d, hdd⟩ := not_forall.1 hS
          refine ⟨(encode m, d), Or.inr ?_⟩
          rw [Data.natOf_encode]
          exact ⟨hm2, Or.inr (Or.inl hdd)⟩
      · refine ⟨(encode m, .nil), Or.inr ?_⟩
        rw [Data.natOf_encode]
        exact ⟨hm2, Or.inl hd⟩
    · exact ⟨(.nil, .nil), Or.inl hsize⟩
  · rintro ⟨w, hw | ⟨hm2, hor⟩⟩ hb
    · exact hw hb.2
    · obtain ⟨hd, hS, hD⟩ := hb.1 (Data.natOf w.1) hm2
      rcases hor with h | h | h
      · exact h hd
      · exact h (hS _)
      · exact h (hD _)

end

/-! ## The rejection of long answers, violated -/

section

variable {ℓ : ℕ} (V : Verifier ℓ)

/-- **A witness that the decider accepts a long answer at index `n`**: a tuple of two questions
and two answers, one of the answers longer than `T`, and a step budget within which the
decider's run on the tuple returns `true`. The budget is what makes the acceptance, a `Σ₁`
statement, testable. -/
def LongAcceptance (n T : ℕ) (w : (BitStr × BitStr × BitStr × BitStr) × ℕ) : Prop :=
  (T < w.1.2.2.1.length ∨ T < w.1.2.2.2.length) ∧
    Machine.runForD (encode V.decider.prog)
      (encode (n, w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2)) w.2 = some (encode true)

/-- The witness test, as a `Bool`. -/
def longAcceptanceB (n T : ℕ) (w : (BitStr × BitStr × BitStr × BitStr) × ℕ) : Bool :=
  (decide (T + 1 ≤ w.1.2.2.1.length) || decide (T + 1 ≤ w.1.2.2.2.length)) &&
    decide (Machine.runForD (encode V.decider.prog)
      (encode (n, w.1.1, w.1.2.1, w.1.2.2.1, w.1.2.2.2)) w.2 = some (encode true))

theorem longAcceptanceB_iff (n T : ℕ) (w : (BitStr × BitStr × BitStr × BitStr) × ℕ) :
    V.longAcceptanceB n T w = true ↔ V.LongAcceptance n T w := by
  simp only [longAcceptanceB, LongAcceptance, Bool.and_eq_true, Bool.or_eq_true,
    decide_eq_true_eq, Nat.succ_le_iff]

/-- **Rejection of long answers fails exactly when some witness works**: `RejectsLong` is a
universal statement over tuples, so its negation is a search for a tuple, and acceptance on
the tuple is a search for a budget, `Machine.runForD` returning the result of a run within
its budget (`Machine.runForD_eq_some_iff`). -/
theorem not_rejectsLong_iff_exists (n T : ℕ) :
    ¬ V.RejectsLong n T ↔ ∃ w, V.LongAcceptance n T w := by
  constructor
  · intro h
    simp only [RejectsLong, not_forall, not_not] at h
    obtain ⟨x, y, a, b, hlen, t, ht⟩ := h
    exact ⟨((x, y, a, b), t), hlen,
      (Machine.runForD_eq_some_iff ⟨encode true, t, le_rfl, ht⟩).2 ⟨t, ht⟩⟩
  · rintro ⟨⟨⟨x, y, a, b⟩, k⟩, hlen, hrun⟩ h
    exact h x y a b hlen (Machine.runs_of_runForD hrun)

end

section

variable {α : Type*} [Primcodable α] {ℓ : ℕ} {V : α → Verifier ℓ}

/-- The search space of `rePred_not_rejectsLong`: a witness paired with the parameters. -/
abbrev LongZ (α : Type*) := (α × ℕ) × ((BitStr × BitStr × BitStr × BitStr) × ℕ)

theorem computable_longInput :
    Computable fun z : LongZ α =>
      (encode (z.1.2, z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2) : Data) := by
  have hw : Computable fun z : LongZ α => z.2.1 := Computable.fst.comp Computable.snd
  have hn : Computable fun z : LongZ α => z.1.2 := Computable.snd.comp Computable.fst
  have hx : Computable fun z : LongZ α => z.2.1.1 := Computable.fst.comp hw
  have hy : Computable fun z : LongZ α => z.2.1.2.1 :=
    Computable.fst.comp (Computable.snd.comp hw)
  have ha : Computable fun z : LongZ α => z.2.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hw))
  have hb : Computable fun z : LongZ α => z.2.1.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hw))
  have hebs : Computable fun l : BitStr => (encode l : Data) := Cost.primrec_encode_bitStr.to_comp
  exact Data.primrec_cons.to_comp.comp (Data.primrec_encode_nat.to_comp.comp hn)
    (Data.primrec_cons.to_comp.comp (hebs.comp hx)
      (Data.primrec_cons.to_comp.comp (hebs.comp hy)
        (Data.primrec_cons.to_comp.comp (hebs.comp ha) (hebs.comp hb))))

theorem computable_longRun (hV : ComputablyPresented V) :
    Computable fun z : LongZ α =>
      Machine.runForD (encode (V z.1.1).decider.prog)
        (encode (z.1.2, z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2)) z.2.2 :=
  Computable.comp (f := fun q : (Data × Data) × ℕ => Machine.runForD q.1.1 q.1.2 q.2)
    (g := fun z : LongZ α =>
      (((encode (V z.1.1).decider.prog : Data),
        (encode (z.1.2, z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2) : Data)), z.2.2))
    Machine.primrec_runForD.to_comp
    (((hV.deciderProg.comp (Computable.fst.comp Computable.fst)).pair computable_longInput).pair
      (Computable.snd.comp Computable.snd))

theorem computable_longRunB (hV : ComputablyPresented V) :
    Computable fun z : LongZ α =>
      decide (Machine.runForD (encode (V z.1.1).decider.prog)
        (encode (z.1.2, z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2)) z.2.2
          = some (encode true)) :=
  -- the constant is taken at the `Primrec` level over `Option Data`: `Computable.const` over
  -- the search space itself is what made `rePred_not_isBounded` take eight minutes to elaborate
  Computable.comp (f := fun r : Option Data => decide (r = some (encode true)))
    (g := fun z : LongZ α =>
      Machine.runForD (encode (V z.1.1).decider.prog)
        (encode (z.1.2, z.2.1.1, z.2.1.2.1, z.2.1.2.2.1, z.2.1.2.2.2)) z.2.2)
    (Cost.primrec_optionDataEqB.comp (Primrec.id.pair (Primrec.const (some (encode true))))).to_comp
    (computable_longRun hV)

theorem computable_longLen {T : α → ℕ → ℕ}
    (hT : Computable fun q : α × ℕ => T q.1 q.2) :
    Computable fun z : LongZ α =>
      (decide (T z.1.1 z.1.2 + 1 ≤ z.2.1.2.2.1.length)
        || decide (T z.1.1 z.1.2 + 1 ≤ z.2.1.2.2.2.length)) := by
  have hw : Computable fun z : LongZ α => z.2.1 := Computable.fst.comp Computable.snd
  have ha : Computable fun z : LongZ α => z.2.1.2.2.1 :=
    Computable.fst.comp (Computable.snd.comp (Computable.snd.comp hw))
  have hb : Computable fun z : LongZ α => z.2.1.2.2.2 :=
    Computable.snd.comp (Computable.snd.comp (Computable.snd.comp hw))
  have hTq : Computable fun z : LongZ α => T z.1.1 z.1.2 + 1 :=
    Computable.comp (f := Nat.succ) (g := fun z : LongZ α => T z.1.1 z.1.2)
      Primrec.succ.to_comp (hT.comp Computable.fst)
  have hA : Computable fun z : LongZ α => decide (T z.1.1 z.1.2 + 1 ≤ z.2.1.2.2.1.length) :=
    Computable.comp (f := fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (g := fun z : LongZ α => (T z.1.1 z.1.2 + 1, z.2.1.2.2.1.length))
      Cost.primrec_natLeB.to_comp (hTq.pair (Primrec.list_length.to_comp.comp ha))
  have hB : Computable fun z : LongZ α => decide (T z.1.1 z.1.2 + 1 ≤ z.2.1.2.2.2.length) :=
    Computable.comp (f := fun p : ℕ × ℕ => decide (p.1 ≤ p.2))
      (g := fun z : LongZ α => (T z.1.1 z.1.2 + 1, z.2.1.2.2.2.length))
      Cost.primrec_natLeB.to_comp (hTq.pair (Primrec.list_length.to_comp.comp hb))
  exact Primrec.or.to_comp.comp hA hB

theorem computable_longAcceptanceB (hV : ComputablyPresented V) {T : α → ℕ → ℕ}
    (hT : Computable fun q : α × ℕ => T q.1 q.2) :
    Computable fun z : LongZ α => (V z.1.1).longAcceptanceB z.1.2 (T z.1.1 z.1.2) z.2 := by
  unfold longAcceptanceB
  exact Primrec.and.to_comp.comp (computable_longLen hT) (computable_longRunB hV)

/-- **The acceptance of a long answer is recursively enumerable** for a computably presented
family and a computable answer bound: `Verifier.not_rejectsLong_iff_exists` turns the failure
of `RejectsLong` into a search, `longAcceptanceB` runs the test — the length comparison and one
budgeted run of the decider — and `REPred.of_computable_exists` does the searching. This is the
third disjunct of `Verifier.not_inClassB_iff`. -/
theorem rePred_not_rejectsLong (hV : ComputablyPresented V) {T : α → ℕ → ℕ}
    (hT : Computable fun q : α × ℕ => T q.1 q.2) :
    REPred fun q : α × ℕ => ¬ (V q.1).RejectsLong q.2 (T q.1 q.2) := by
  refine (REPred.of_computable_exists (β := (BitStr × BitStr × BitStr × BitStr) × ℕ)
    (test := fun (q : α × ℕ) w => (V q.1).longAcceptanceB q.2 (T q.1 q.2) w)
    (computable_longAcceptanceB hV hT)).of_eq fun q => ?_
  rw [not_rejectsLong_iff_exists]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, ((V q.1).longAcceptanceB_iff q.2 (T q.1 q.2) w).1 hw⟩,
    fun ⟨w, hw⟩ => ⟨w, ((V q.1).longAcceptanceB_iff q.2 (T q.1 q.2) w).2 hw⟩⟩

end

/-- **The boundedness violation is recursively enumerable** for a computably presented family:
`Verifier.not_isBounded_iff_exists` turns it into a search, `Verifier.boundViolationB` runs the
test, and `REPred.of_computable_exists` does the searching. -/
theorem rePred_not_isBounded {α : Type*} [Primcodable α] {ℓ : ℕ} {V : α → Verifier ℓ}
    (hV : ComputablyPresented V) :
    REPred fun q : α × ℕ => ¬ (V q.1).IsBounded q.2 := by
  -- the pieces of the test, as functions of `((a, lam), w)`
  have ha : Computable fun z : (α × ℕ) × (Data × Data) => z.1.1 :=
    Computable.fst.comp Computable.fst
  have hlam : Computable fun z : (α × ℕ) × (Data × Data) => z.1.2 :=
    Computable.snd.comp Computable.fst
  have hidx : Computable fun z : (α × ℕ) × (Data × Data) => Data.natOf z.2.1 :=
    (Data.primrec_natOf.comp Primrec.fst).to_comp.comp Computable.snd
  have hinp : Computable fun z : (α × ℕ) × (Data × Data) => z.2.2 :=
    (Primrec.snd.to_comp).comp Computable.snd
  have hsize : Computable fun z : (α × ℕ) × (Data × Data) => (V z.1.1).size :=
    Primrec.nat_max.to_comp.comp (Data.primrec_size.to_comp.comp (hV.samplerProg.comp ha))
      (Data.primrec_size.to_comp.comp (hV.deciderProg.comp ha))
  have hdim : Computable fun z : (α × ℕ) × (Data × Data) =>
      (V z.1.1).sampler.dim (Data.natOf z.2.1) := hV.dim.comp (ha.pair hidx)
  have hpow : Computable fun z : (α × ℕ) × (Data × Data) => Data.natOf z.2.1 ^ z.1.2 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp hidx hlam
  have hbudget : Computable fun z : (α × ℕ) × (Data × Data) =>
      boundBudget z.1.2 (Data.natOf z.2.1) z.2.2 :=
    Primrec.nat_mul.to_comp.comp hpow
      ((Primrec₂.unpaired'.1 Nat.Primrec.pow).to_comp.comp
        (Primrec.succ.to_comp.comp ((Data.primrec_size.to_comp).comp hinp)) hlam)
  have hcfg : Computable fun z : (α × ℕ) × (Data × Data) =>
      (Data.cons (encode (Data.natOf z.2.1)) z.2.2 : Data) := by
    refine (Data.primrec_cons.to_comp.comp
      (((Data.primrec_normBin.comp Primrec.fst).to_comp).comp Computable.snd) hinp).of_eq
      fun z => ?_
    rw [Data.encode_natOf]
  have htest : Computable fun z : (α × ℕ) × (Data × Data) =>
      (V z.1.1).boundViolationB z.1.2 z.2 := by
    have hS : Computable fun z : (α × ℕ) × (Data × Data) =>
        Machine.haltsWithinB (encode (V z.1.1).sampler.prog)
          (Data.cons (encode (Data.natOf z.2.1)) z.2.2)
          (boundBudget z.1.2 (Data.natOf z.2.1) z.2.2) :=
      Computable.comp (f := fun q : (Data × Data) × ℕ => Machine.haltsWithinB q.1.1 q.1.2 q.2)
        (g := fun z : (α × ℕ) × (Data × Data) =>
          (((encode (V z.1.1).sampler.prog : Data),
            (Data.cons (encode (Data.natOf z.2.1)) z.2.2 : Data)),
            boundBudget z.1.2 (Data.natOf z.2.1) z.2.2))
        Machine.primrec_haltsWithinB.to_comp
        (((hV.samplerProg.comp ha).pair hcfg).pair hbudget)
    have hD : Computable fun z : (α × ℕ) × (Data × Data) =>
        Machine.haltsWithinB (encode (V z.1.1).decider.prog)
          (Data.cons (encode (Data.natOf z.2.1)) z.2.2)
          (boundBudget z.1.2 (Data.natOf z.2.1) z.2.2) :=
      Computable.comp (f := fun q : (Data × Data) × ℕ => Machine.haltsWithinB q.1.1 q.1.2 q.2)
        (g := fun z : (α × ℕ) × (Data × Data) =>
          (((encode (V z.1.1).decider.prog : Data),
            (Data.cons (encode (Data.natOf z.2.1)) z.2.2 : Data)),
            boundBudget z.1.2 (Data.natOf z.2.1) z.2.2))
        Machine.primrec_haltsWithinB.to_comp
        (((hV.deciderProg.comp ha).pair hcfg).pair hbudget)
    have hle1 : Computable fun z : (α × ℕ) × (Data × Data) => decide ((V z.1.1).size ≤ z.1.2) :=
      Cost.primrec_natLeB.to_comp.comp (hsize.pair hlam)
    have hle2 : Computable fun z : (α × ℕ) × (Data × Data) =>
        decide (2 ≤ Data.natOf z.2.1) :=
      (Cost.primrec_natLeB.comp ((Primrec.const 2).pair
        (Data.primrec_natOf.comp Primrec.fst))).to_comp.comp Computable.snd
    have hle3 : Computable fun z : (α × ℕ) × (Data × Data) =>
        decide ((V z.1.1).sampler.dim (Data.natOf z.2.1) ≤ Data.natOf z.2.1 ^ z.1.2) :=
      Cost.primrec_natLeB.to_comp.comp (hdim.pair hpow)
    unfold boundViolationB
    exact Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hle1)
      (Primrec.and.to_comp.comp hle2
        (Primrec.or.to_comp.comp
          (Primrec.or.to_comp.comp (Primrec.not.to_comp.comp hle3)
            (Primrec.not.to_comp.comp hS))
          (Primrec.not.to_comp.comp hD)))
  refine (REPred.of_computable_exists (β := Data × Data)
    (test := fun (q : α × ℕ) (w : Data × Data) => (V q.1).boundViolationB q.2 w)
    htest).of_eq fun q => ?_
  rw [not_isBounded_iff_exists]
  exact ⟨fun ⟨w, hw⟩ => ⟨w, ((V q.1).boundViolationB_iff q.2 w).1 hw⟩,
    fun ⟨w, hw⟩ => ⟨w, ((V q.1).boundViolationB_iff q.2 w).2 hw⟩⟩


end Verifier

/-! ## The semidecider -/

namespace Halting

variable {G : GapCompression} {U : UniversalMachine}

/-- **Obligation O3 from the tabulation of O2, in a value model r.e. from below.** For a
computably presented family of verifiers, a computable tabulation whose game has the value of
`𝒱_n` in the model at every `n`-bounded string, and a lower semidecider for the value, a closed
program halts on `encode (x, n)` exactly off the class `B` of the model at level `n` —
obligation O3 of the halting reduction, applied by `halting_reduction_lower` through
`exists_sem_lower`.

The three disjuncts of `Verifier.not_inClassB_iff` are enumerated separately — the
boundedness violation by `Verifier.rePred_not_isBounded`, the acceptance of a long answer by
`Verifier.rePred_not_rejectsLong`, the value by the lower semidecider on the tabulation
(`lem:value-lower-approx` at `ValueModel.tensor`) — and merged by dovetailing (`REPred.or`). -/
theorem exists_sem_of_tab (ω : ValueModel) (hlow : ω.LowerRE)
    (hV : Verifier.ComputablyPresented (Vof G U))
    (tab : BitStr → ℕ → GameData) (htab : Computable fun q : BitStr × ℕ => tab q.1 q.2)
    (hval : ∀ (x : BitStr) (n : ℕ), (Vof G U x).IsBounded n →
      ω.val (tab x n).game = (Vof G U x).val ω n (ansBound G x n)) :
    ∃ S : Prog, S.WellScoped 1 ∧
      ∀ (x : BitStr) (n : ℕ), Halts S (encode (x, n)) ↔ x ∉ classB G U ω n := by
  have hre : REPred fun q : BitStr × ℕ => q.1 ∉ classB G U ω q.2 := by
    refine (REPred.or (REPred.or (Verifier.rePred_not_isBounded hV)
      (Verifier.rePred_not_rejectsLong hV (computable_ansBound G)))
      (hlow.comp htab 1 2)).of_eq fun q => ?_
    rw [Halting.mem_classB_iff, Verifier.not_inClassB_iff]
    simp only [Nat.cast_one, Nat.cast_ofNat]
    by_cases hb : (Vof G U q.1).IsBounded q.2
    · rw [hval q.1 q.2 hb, or_assoc]
    · simp [hb]
  exact Cost.exists_semidecider_prod_nat (p := fun x n => x ∉ classB G U ω n) hre

/-- **The family `Vof` is computably presented.** All three fields, and all three are O2's:
the two programs by `computable_sampData`/`sampData_eq` and
`computable_decProgData`/`decProgData_eq`, and the third — the sampler's dimension,
*unconditionally* in the string and the level — by the re-budgeted `dimOf` read back by
`dimOf_eq`. That `dimOf_eq` carries no hypothesis is the whole point: `ComputablyPresented`
asks for the true dimension at every string and every level, including `n = 0` and `n = 1`,
and the budget `IsBounded n` supplies cannot reach those. What supplies it instead is
`GapCompression.sampler_time`, which holds for every parameter and every index. -/
theorem computablyPresented_Vof (G : GapCompression) (U : UniversalMachine) :
    Verifier.ComputablyPresented (Vof G U) where
  samplerProg := (computable_sampData G).of_eq fun x => sampData_eq G x
  deciderProg := (computable_decProgData G U).of_eq fun x => decProgData_eq G U x
  dim := (computable_dimOf_fst G).of_eq fun q => dimOf_eq G U q.1 q.2

/-- **Obligation O3, with no hypotheses left but the lower semidecider.** Both arguments of
`exists_sem_of_tab` are discharged by O2: the computable presentation by the re-budgeted
sampler runs, and `hval` — the value equality at every `n`-bounded string, in both directions
and with no synchronicity — by the doubled question set of `Foundations/GameDouble.lean`
(`tab_val`).

This is the repair blueprint `lem:halting-semidecider` records as the first of three, and the
only one that changes nothing outside the tabulation: the two alternatives were to make
`Decider.wrap` reject unequal answers at equal questions, which changes what a string
*denotes* and so reopens `accOf_iff`, the classes and `thm:compression`; or to put
synchronicity into `classB`, which moves the cost into `compr_spec`, a field of the one
obligation still open. -/
theorem exists_sem_lower (G : GapCompression) (U : UniversalMachine) (ω : ValueModel)
    (hlow : ω.LowerRE) :
    ∃ S : Prog, S.WellScoped 1 ∧
      ∀ (x : BitStr) (n : ℕ), Halts S (encode (x, n)) ↔ x ∉ classB G U ω n :=
  exists_sem_of_tab ω hlow (computablyPresented_Vof G U) (tab G U) (tab_computable G U)
    (tab_val G U ω)

/-- **Obligation O3 for the tensor-product value, with no hypotheses.** -/
theorem exists_sem (G : GapCompression) (U : UniversalMachine) :
    ∃ S : Prog, S.WellScoped 1 ∧
      ∀ (x : BitStr) (n : ℕ), Halts S (encode (x, n)) ↔ x ∉ classB G U .tensor n :=
  exists_sem_lower G U .tensor ValueModel.tensor_lowerRE

-- The tabulation is opaque from here on, as in `halting_reduction`: the semidecider below only
-- ever feeds it to `tab_computable`, and letting unification unfold it costs more heartbeats
-- than any budget worth setting.
attribute [local irreducible] tab

/-- **Obligation O3 for the `coRE` direction, in a value model r.e. from above**: a closed
program halting on `encode (x, n)` exactly off `classOne ω n`, that is, when the tabulated
game at level `n` has value below `1` — the upper semidecider at the threshold `1/1`,
composed with the computable tabulation. At `ValueModel.commuting` this is the role Lin's
proof gives to the NPA hierarchy (`Lin25`). No boundedness is involved: `classOne` is read on
the tabulation. -/
theorem exists_sem_upper (G : GapCompression) (U : UniversalMachine) (ω : ValueModel)
    (hup : ω.UpperRE) :
    ∃ S : Prog, S.WellScoped 1 ∧
      ∀ (x : BitStr) (n : ℕ), Halts S (encode (x, n)) ↔ x ∉ classOne G U ω n := by
  refine Cost.exists_semidecider_prod_nat (p := fun x n => x ∉ classOne G U ω n)
    ((hup.comp (tab_computable G U) 1 1).of_eq fun q => ?_)
  simp only [Nat.cast_one, div_one, mem_classOne_iff, not_not]

end Halting

end MIPRE

end


