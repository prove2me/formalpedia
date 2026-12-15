-- Prove2me | Definitions.hex_b9.hex_2c.Def_NCTSof15
-- name    : NCTSof15
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:21:27.13317+00:00
-- url     : https://prove2.me/theorems/b92ce4ca-60a6-572d-97ea-21289b2223ff
-- title:
--   Effective tabulation of bounded verifiers
-- statement:
--   Bounded enumeration converts the verifier into a finite game table. Transporting the strategies preserves the synchronous value, providing the link between the computational and game descriptions.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/SyncTransport.lean
--   Companion modules in the same revision include MIPRE.Foundations.Halting.Wrapper, MIPRE.Foundations.Halting.Enumerate, MIPRE.Foundations.Halting.Tabulate.

import Mathlib.Data.List.NodupEquivFin
import Mathlib.Algebra.BigOperators.Fin
import Definitions.hex_13.hex_79.Def_NCTSof13
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_0b.hex_39.Def_NCTSof11
import Definitions.hex_f4.hex_19.Def_NCTSof02
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_7b.hex_30.Def_NCTSof12

/- MIPRE.Foundations.Halting.Wrapper -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Reading a string as a normal form verifier: the wrapper decider

Blueprint `rem:compression-abstract`, item 1: a string of the compressibility criterion is a
pair `(λ, 𝒟)` of a parameter and a decider program, read as the verifier
`(S^compr_λ, wrap 𝒟)`. The wrapper is what makes the pair a *normal form* verifier: the one
structural requirement of `def:normal-verifier` is `Verifier.accepts_length`, that the decider
accept only questions of the sampler's dimension — the paper's step 1, "compute the dimension
`s(n)` of the sampler and check `|x| = |y| = s(n)`; if not, reject".

Nothing else has to be enforced. Synchronicity at an index and the answer-length bound are
conditions on *membership in the classes* (`Verifier.InClassA`, `InClassB`), not on
well-formedness, so the wrapper leaves them to the class definition; and the paper's timeout
counter is likewise not needed here, since a decider that fails to halt simply fails to be
`n`-bounded, and its string then lies in neither class.

* `Prog.wrapCore univ sampProg dec`: on input `(N, x, y, a, b)`, run `sampProg` on
  `(N, dimension)` through the universal machine `univ`, convert the dimension to unary, compare
  it with the lengths of `x` and of `y`, and run `dec` on the whole input through `univ` if both
  match, rejecting otherwise.
* The three forward runs (`wrapCore_runs_of_eq`, `wrapCore_runs_of_ne_left`,
  `wrapCore_runs_of_ne_right`) and the inversion `wrapCore_halts_of`, which is what turns them
  into the characterization of acceptance.
* `Decider.wrap`, `Decider.wrap_accepts`, and `Verifier.ofSamplerDeciderD`, the normal form
  verifier a pair denotes. The decider component is a *datum* run by the universal machine,
  not a program: a string carries data, a datum that is not the encoding of any program still
  has to name a verifier, and reading it as a program would need a decoder with a fallback
  (once `Cost.progNorm`, in a module since removed) that the compressor's decider of
  obligation O4 would then have to reimplement in the ambient model — its tree-grammar check
  as a worklist program — only to reproduce a fallback nobody wanted. On the encoding of a program the two
  readings agree (`wrap_accepts_prog`, by `UniversalMachine.time_le` and `halts_of`), and
  `Verifier.ofSamplerDecider` is that special case, which the two distinguished strings use.
-/

namespace MIPRE

open Cost

namespace Cost.Prog

open Data

/-! ## The program -/

/-- One length check, reusable for both questions: read the length of the bit string at index
`i`, compare it with the unary numeral at index `j`, and continue with `c` if they agree,
rejecting otherwise. -/
def wrapCheck (i j : ℕ) (c : Prog) : Prog :=
  .let_ (callVar i lenProg)
    (.let_ (.cons (.var 0) (.var (j + 1)))
      (.let_ (callVar 0 eqBitsProg)
        (.elim 0 .nil c)))

/-- The environment `wrapCheck` hands to its continuation. -/
def wrapCheckEnv (l : BitStr) (m : ℕ) (env : Env) : Env :=
  .nil :: .nil :: encode true :: .cons (Data.ofNat l.length) (Data.ofNat m) ::
    Data.ofNat l.length :: env

/-- The last step: run the string's decider — the datum `decD`, which the string carries and
which need not be the encoding of any program — on the whole input, through `univ`. At this
point the input sits at index `19`. -/
def wrapTail (univ : Prog) (decD : Data) : Prog :=
  .let_ (.cons (.const decD) (.var 19)) (callVar 0 univ)

/-- The head: compute the sampler's dimension at the input index, in unary. -/
def wrapHead (univ sampProg c : Prog) : Prog :=
  .elim 0 .nil
    (.let_ (.cons (.const (encode sampProg))
        (.cons (.var 0) (.const (encode CL.Sampler.Query.dimension))))
      (.let_ (callVar 0 univ)
        (.let_ (callVar 0 toUnaryProg) c)))

/-- The prefix: the head, then the two questions taken apart. -/
def wrapPre (univ sampProg c : Prog) : Prog :=
  wrapHead univ sampProg (.elim 4 .nil (.elim 1 .nil c))

/-- The wrapper's program. Input: `encode (N, x, y, a, b)`. -/
def wrapCore (univ sampProg : Prog) (decD : Data) : Prog :=
  wrapPre univ sampProg (wrapCheck 2 4 (wrapCheck 5 9 (wrapTail univ decD)))

theorem wrapCheck_wellScoped {i j n : ℕ} (hi : i < n) (hj : j < n) {c : Prog}
    (hc : c.WellScoped (n + 5)) : (wrapCheck i j c).WellScoped n :=
  ⟨callVar_wellScoped hi lenProg_wellScoped,
    ⟨⟨by simp [WellScoped], by simpa [WellScoped] using hj⟩,
      ⟨callVar_wellScoped (by omega) eqBitsProg_wellScoped,
        ⟨by simp, trivial, by simpa [show n + 1 + 1 + 1 + 2 = n + 5 by omega] using hc⟩⟩⟩⟩

theorem wrapTail_wellScoped {univ : Prog} (hU : univ.WellScoped 1) (decD : Data) :
    (wrapTail univ decD).WellScoped 20 :=
  ⟨⟨trivial, by simp [WellScoped]⟩, callVar_wellScoped (by simp) hU⟩

theorem wrapHead_wellScoped {univ : Prog} (hU : univ.WellScoped 1) (sampProg : Prog) {c : Prog}
    (hc : c.WellScoped 6) : (wrapHead univ sampProg c).WellScoped 1 := by
  refine ⟨by simp, trivial, ?_⟩
  refine ⟨⟨trivial, ⟨by simp [WellScoped], trivial⟩⟩, ?_⟩
  refine ⟨callVar_wellScoped (by simp) hU, ?_⟩
  exact ⟨callVar_wellScoped (by simp) toUnaryProg_wellScoped, hc⟩

theorem wrapPre_wellScoped {univ : Prog} (hU : univ.WellScoped 1) (sampProg : Prog) {c : Prog}
    (hc : c.WellScoped 10) : (wrapPre univ sampProg c).WellScoped 1 :=
  wrapHead_wellScoped hU sampProg ⟨by simp, trivial, ⟨by simp, trivial, hc⟩⟩

theorem wrapCore_wellScoped {univ : Prog} (hU : univ.WellScoped 1) (sampProg : Prog)
    (decD : Data) : (wrapCore univ sampProg decD).WellScoped 1 :=
  wrapPre_wellScoped hU sampProg
    (wrapCheck_wellScoped (by omega) (by omega)
      (wrapCheck_wellScoped (by omega) (by omega) (wrapTail_wellScoped hU decD)))

/-! ## The length check -/

section Check

variable {i j : ℕ} {c : Prog} {env : Env} {l : BitStr} {m : ℕ}

theorem len_run (z : BitStr) :
    ∃ t, lenProg.Runs (encode z) (Data.ofNat z.length) t := by
  obtain ⟨t, -, h⟩ := lenProg_runs (z.map Data.ofBool)
  refine ⟨t, ?_⟩
  rw [encode_bitStr_eq_list]
  simpa using h

theorem eq_run (p q : ℕ) :
    ∃ t, eqBitsProg.Runs (.cons (Data.ofNat p) (Data.ofNat q)) (encode (decide (p = q))) t := by
  obtain ⟨t, -, h⟩ := eqBitsProg_runs (Data.ofNat p) (Data.ofNat q) []
    ((Data.ofNat p).size + (Data.ofNat q).size) le_rfl
  rw [eqBits_ofNat] at h
  exact ⟨t, h⟩

theorem wrapCheck_runs_of_ne (hi : env.get i = encode l) (hj : env.get j = Data.ofNat m)
    (hne : l.length ≠ m) : ∃ t, Eval env (wrapCheck i j c) .nil t := by
  obtain ⟨t₁, h₁⟩ := len_run l
  obtain ⟨t₂, h₂⟩ := eq_run l.length m
  exact ⟨_, Eval.let_ (callVar_eval lenProg_wellScoped hi h₁)
    (Eval.let_ (Eval.cons
        (Eval.var_of_get (env := Data.ofNat l.length :: env) (i := 0)
          (v := Data.ofNat l.length) (by simp))
        (Eval.var_of_get (env := Data.ofNat l.length :: env) (i := j + 1)
          (v := Data.ofNat m) (by simpa using hj)))
      (Eval.let_ (callVar_eval eqBitsProg_wellScoped (i := 0)
          (v := .cons (Data.ofNat l.length) (Data.ofNat m)) (by simp) h₂)
        (Eval.elim_nil (i := 0)
          (show Env.get (encode (decide (l.length = m)) ::
              Data.cons (Data.ofNat l.length) (Data.ofNat m) ::
              Data.ofNat l.length :: env) 0 = Data.nil by
            simp [hne, encode_bool, Data.ofBool])
          (Eval.nil _))))⟩

theorem wrapCheck_runs_of_eq (hi : env.get i = encode l) (hj : env.get j = Data.ofNat m)
    (heq : l.length = m) {r : Data} {t : ℕ} (hc : Eval (wrapCheckEnv l m env) c r t) :
    ∃ t', Eval env (wrapCheck i j c) r t' := by
  obtain ⟨t₁, h₁⟩ := len_run l
  obtain ⟨t₂, h₂⟩ := eq_run l.length m
  have hc' : Eval (Data.nil :: Data.nil :: encode (decide (l.length = m)) ::
      Data.cons (Data.ofNat l.length) (Data.ofNat m) :: Data.ofNat l.length :: env) c r t := by
    simpa [wrapCheckEnv, heq] using hc
  exact ⟨_, Eval.let_ (callVar_eval lenProg_wellScoped hi h₁)
    (Eval.let_ (Eval.cons
        (Eval.var_of_get (env := Data.ofNat l.length :: env) (i := 0)
          (v := Data.ofNat l.length) (by simp))
        (Eval.var_of_get (env := Data.ofNat l.length :: env) (i := j + 1)
          (v := Data.ofNat m) (by simpa using hj)))
      (Eval.let_ (callVar_eval eqBitsProg_wellScoped (i := 0)
          (v := .cons (Data.ofNat l.length) (Data.ofNat m)) (by simp) h₂)
        (Eval.elim_cons (i := 0) (a := .nil) (b := .nil)
          (by simp [heq, encode_bool, Data.ofBool]) hc')))⟩

/-- **Inversion.** A run of the check either fails the comparison and returns `nil`, or passes
it and is a run of the continuation. -/
theorem wrapCheck_inv (hi : env.get i = encode l) (hj : env.get j = Data.ofNat m)
    {r : Data} {t : ℕ} (h : Eval env (wrapCheck i j c) r t) :
    (l.length ≠ m ∧ r = .nil) ∨ (l.length = m ∧ ∃ t', Eval (wrapCheckEnv l m env) c r t') := by
  obtain ⟨t₁, h₁⟩ := len_run l
  obtain ⟨t₂, h₂⟩ := eq_run l.length m
  change Eval env (.let_ (callVar i lenProg) _) r t at h
  cases h with
  | let_ hA hB =>
    obtain ⟨rfl, -⟩ := hA.deterministic (callVar_eval lenProg_wellScoped hi h₁)
    cases hB with
    | let_ hC hD =>
      obtain ⟨rfl, -⟩ := hC.deterministic
        (Eval.cons (Eval.var_of_get (i := 0) (v := Data.ofNat l.length) (by simp))
          (Eval.var_of_get (i := j + 1) (v := Data.ofNat m) (by simpa using hj)))
      cases hD with
      | let_ hE hF =>
        obtain ⟨rfl, -⟩ := hE.deterministic (callVar_eval eqBitsProg_wellScoped (i := 0)
          (v := .cons (Data.ofNat l.length) (Data.ofNat m)) (by simp) h₂)
        by_cases hlm : l.length = m
        · refine Or.inr ⟨hlm, ?_⟩
          cases hF with
          | elim_nil hn _ => simp [hlm, encode_bool, Data.ofBool] at hn
          | elim_cons hcx hrest =>
            simp only [Env.get_cons_zero, hlm, decide_true, encode_bool, Data.ofBool] at hcx
            obtain ⟨rfl, rfl⟩ := Data.cons.inj hcx
            exact ⟨_, by simpa [wrapCheckEnv, hlm] using hrest⟩
        · refine Or.inl ⟨hlm, ?_⟩
          cases hF with
          | elim_nil _ hnil => cases hnil; rfl
          | elim_cons hcx _ => simp [hlm, encode_bool, Data.ofBool] at hcx

end Check

/-! ## The whole run -/

section Runs

variable {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ) (decD : Data)
  (n : ℕ) (x y a b : BitStr)

/-- The environment the prefix hands to the first length check. -/
def wrapPreEnv : Env :=
  [encode y, .cons (encode a) (encode b), encode x,
    .cons (encode y) (.cons (encode a) (encode b)), Data.ofNat (S.dim n), encode (S.dim n),
    .cons (encode S.prog) (Data.cons (encode n) (encode CL.Sampler.Query.dimension)), encode n,
    .cons (encode x) (.cons (encode y) (.cons (encode a) (encode b))), encode (n, x, y, a, b)]

theorem dim_run :
    ∃ t, U.univ.Runs (.cons (encode S.prog) (Data.cons (encode n) (encode CL.Sampler.Query.dimension)))
      (encode (S.dim n)) t := by
  obtain ⟨t, ht⟩ := S.runs_dimension n
  obtain ⟨t', -, h⟩ := U.time_le S.prog _ _ t ht
  exact ⟨t', h⟩

theorem toUnary_run (k : ℕ) : ∃ t, toUnaryProg.Runs (encode k) (Data.ofNat k) t := by
  obtain ⟨t, -, h⟩ := toUnaryProg_runs k
  exact ⟨t, h⟩

theorem input_cons :
    (encode (n, x, y, a, b) : Data) =
      .cons (encode n) (.cons (encode x) (.cons (encode y) (.cons (encode a) (encode b)))) := rfl

/-- The prefix runs, whatever the continuation does. -/
theorem wrapPre_runs {c : Prog} {r : Data} {t : ℕ}
    (hc : Eval (wrapPreEnv S n x y a b) c r t) :
    ∃ t', Eval [encode (n, x, y, a, b)] (wrapPre U.univ S.prog c) r t' := by
  obtain ⟨t₁, h₁⟩ := dim_run U S n
  obtain ⟨t₂, h₂⟩ := toUnary_run (S.dim n)
  exact ⟨_, Eval.elim_cons (env := [encode (n, x, y, a, b)]) (i := 0) (a := encode n)
    (b := .cons (encode x) (.cons (encode y) (.cons (encode a) (encode b))))
    (by rw [Env.get_cons_zero, input_cons])
    (Eval.let_ (Eval.cons (Eval.const _ _)
        (Eval.cons (Eval.var_of_get (i := 0) (v := encode n) (by simp)) (Eval.const _ _)))
      (Eval.let_ (callVar_eval U.closed (i := 0)
          (v := .cons (encode S.prog) (Data.cons (encode n) (encode CL.Sampler.Query.dimension))) (by simp) h₁)
        (Eval.let_ (callVar_eval toUnaryProg_wellScoped (i := 0) (v := encode (S.dim n))
            (by simp) h₂)
          (Eval.elim_cons (i := 4) (a := encode x)
              (b := .cons (encode y) (.cons (encode a) (encode b))) (by simp)
            (Eval.elim_cons (i := 1) (a := encode y) (b := .cons (encode a) (encode b))
              (by simp) hc)))))⟩

/-- **Inversion of the prefix.** -/
theorem wrapPre_inv {c : Prog} {r : Data} {t : ℕ}
    (h : Eval [encode (n, x, y, a, b)] (wrapPre U.univ S.prog c) r t) :
    ∃ t', Eval (wrapPreEnv S n x y a b) c r t' := by
  obtain ⟨t₁, h₁⟩ := dim_run U S n
  obtain ⟨t₂, h₂⟩ := toUnary_run (S.dim n)
  change Eval [encode (n, x, y, a, b)] (.elim 0 .nil _) r t at h
  cases h with
  | elim_nil hn _ => rw [Env.get_cons_zero, input_cons] at hn; exact absurd hn (by simp)
  | @elim_cons _ _ _ _ A B _ _ hcx hA =>
    rw [Env.get_cons_zero, input_cons] at hcx
    obtain ⟨rfl, rfl⟩ := Data.cons.inj hcx.symm
    cases hA with
    | let_ hB hC =>
      obtain ⟨rfl, -⟩ := hB.deterministic (Eval.cons (Eval.const _ _)
        (Eval.cons (Eval.var_of_get (i := 0) (v := encode n) (by simp)) (Eval.const _ _)))
      cases hC with
      | let_ hD hE =>
        obtain ⟨rfl, -⟩ := hD.deterministic (callVar_eval U.closed (i := 0)
          (v := .cons (encode S.prog) (Data.cons (encode n) (encode CL.Sampler.Query.dimension))) (by simp) h₁)
        cases hE with
        | let_ hF hG =>
          obtain ⟨rfl, -⟩ := hF.deterministic (callVar_eval toUnaryProg_wellScoped (i := 0)
            (v := encode (S.dim n)) (by simp) h₂)
          cases hG with
          | elim_nil hn _ => simp at hn
          | @elim_cons _ _ _ _ A₂ B₂ _ _ hc₂ hH =>
            obtain ⟨rfl, rfl⟩ := Data.cons.inj (by simpa using hc₂.symm)
            cases hH with
            | elim_nil hn _ => simp at hn
            | @elim_cons _ _ _ _ A₃ B₃ _ _ hc₃ hI =>
              obtain ⟨rfl, rfl⟩ := Data.cons.inj (by simpa using hc₃.symm)
              exact ⟨_, hI⟩

/-! ### The three outcomes -/

theorem wrapCore_runs_of_ne_left (hx : x.length ≠ S.dim n) :
    ∃ t, (wrapCore U.univ S.prog decD).Runs (encode (n, x, y, a, b)) .nil t := by
  obtain ⟨t, h⟩ := wrapCheck_runs_of_ne (i := 2) (j := 4) (env := wrapPreEnv S n x y a b)
    (c := wrapCheck 5 9 (wrapTail U.univ decD)) rfl rfl hx
  exact wrapPre_runs U S n x y a b h

theorem wrapCore_runs_of_ne_right (hx : x.length = S.dim n) (hy : y.length ≠ S.dim n) :
    ∃ t, (wrapCore U.univ S.prog decD).Runs (encode (n, x, y, a, b)) .nil t := by
  obtain ⟨t, h⟩ := wrapCheck_runs_of_ne (i := 5) (j := 9)
    (env := wrapCheckEnv x (S.dim n) (wrapPreEnv S n x y a b))
    (c := wrapTail U.univ decD) rfl rfl hy
  obtain ⟨t', h'⟩ := wrapCheck_runs_of_eq (i := 2) (j := 4) (env := wrapPreEnv S n x y a b)
    rfl rfl hx h
  exact wrapPre_runs U S n x y a b h'

theorem wrapCore_runs_of_eq (hx : x.length = S.dim n) (hy : y.length = S.dim n)
    {r : Data} {t₇ : ℕ} (h₇ : U.univ.Runs (.cons decD (encode (n, x, y, a, b))) r t₇) :
    ∃ t, (wrapCore U.univ S.prog decD).Runs (encode (n, x, y, a, b)) r t := by
  have htail : Eval (wrapCheckEnv y (S.dim n) (wrapCheckEnv x (S.dim n)
      (wrapPreEnv S n x y a b))) (wrapTail U.univ decD) r _ :=
    Eval.let_ (Eval.cons (Eval.const _ _)
      (Eval.var_of_get (i := 19) (v := encode (n, x, y, a, b)) (by simp [wrapCheckEnv,
        wrapPreEnv]))) (callVar_eval U.closed (i := 0)
      (v := .cons decD (encode (n, x, y, a, b))) (by simp) h₇)
  obtain ⟨t, h⟩ := wrapCheck_runs_of_eq (i := 5) (j := 9)
    (env := wrapCheckEnv x (S.dim n) (wrapPreEnv S n x y a b)) rfl rfl hy htail
  obtain ⟨t', h'⟩ := wrapCheck_runs_of_eq (i := 2) (j := 4) (env := wrapPreEnv S n x y a b)
    rfl rfl hx h
  exact wrapPre_runs U S n x y a b h'

/-- **The wrapper halts only if the universal machine does on the string's decider.** -/
theorem wrapCore_halts_inv {r : Data} {t : ℕ}
    (h : (wrapCore U.univ S.prog decD).Runs (encode (n, x, y, a, b)) r t) :
    r = .nil ∨ ∃ t', U.univ.Runs (.cons decD (encode (n, x, y, a, b))) r t' := by
  obtain ⟨t₁, h₁⟩ := wrapPre_inv U S n x y a b h
  rcases wrapCheck_inv (i := 2) (j := 4) (env := wrapPreEnv S n x y a b) rfl rfl h₁ with
    ⟨-, hr⟩ | ⟨-, t₂, h₂⟩
  · exact Or.inl hr
  rcases wrapCheck_inv (i := 5) (j := 9)
      (env := wrapCheckEnv x (S.dim n) (wrapPreEnv S n x y a b)) rfl rfl h₂ with
    ⟨-, hr⟩ | ⟨-, t₃, h₃⟩
  · exact Or.inl hr
  refine Or.inr ?_
  change Eval _ (.let_ _ (callVar 0 U.univ)) r t₃ at h₃
  cases h₃ with
  | let_ hA hB =>
    obtain ⟨rfl, -⟩ := hA.deterministic (Eval.cons (Eval.const _ _)
      (Eval.var_of_get (i := 19) (v := encode (n, x, y, a, b))
        (by simp [wrapCheckEnv, wrapPreEnv])))
    obtain ⟨t₄, -, h₄⟩ := callVar_runs_rev U.closed hB
    simp only [Env.get_cons_zero] at h₄
    exact ⟨_, h₄⟩

end Runs

end Cost.Prog

/-! ## The wrapped decider and the verifier a pair denotes -/

namespace Decider

open Cost Cost.Prog

variable {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ) (decD : Data)

/-- The decider a string denotes: the datum `decD` the string carries, run by the universal
machine, wrapped in the question-length check against the sampler `S`. The datum need not be
the encoding of a program; when it is, `encode dec`, the run is a run of `dec`
(`wrap_accepts_prog`). -/
def wrap : Decider :=
  ⟨wrapCore U.univ S.prog decD, wrapCore_wellScoped U.closed _ _⟩

@[simp] theorem wrap_prog : (wrap U S decD).prog = wrapCore U.univ S.prog decD := rfl

/-- **Acceptance of the wrapped decider**: the two questions have the sampler's dimension and
the universal machine, run on the string's decider and the input, returns `true`. -/
theorem wrap_accepts (n : ℕ) (x y a b : BitStr) :
    (wrap U S decD).Accepts n x y a b ↔
      (x.length = S.dim n ∧ y.length = S.dim n ∧
        ∃ t, U.univ.Runs (.cons decD (encode (n, x, y, a, b))) (encode true) t) := by
  constructor
  · rintro ⟨t, ht⟩
    have hne : (encode true : Data) ≠ .nil := by simp [encode_bool, Data.ofBool]
    have hx : x.length = S.dim n := by
      by_contra hx
      obtain ⟨t', h'⟩ := wrapCore_runs_of_ne_left U S decD n x y a b hx
      exact hne (Eval.deterministic ht h').1
    have hy : y.length = S.dim n := by
      by_contra hy
      obtain ⟨t', h'⟩ := wrapCore_runs_of_ne_right U S decD n x y a b hx hy
      exact hne (Eval.deterministic ht h').1
    rcases wrapCore_halts_inv U S decD n x y a b ht with hr | hd
    · exact absurd hr hne
    · exact ⟨hx, hy, hd⟩
  · rintro ⟨hx, hy, td, hd⟩
    exact wrapCore_runs_of_eq U S decD n x y a b hx hy hd

/-- Acceptance when the datum is the encoding of a program `dec`: the universal machine's run
is a run of `dec` (`UniversalMachine.time_le`, `halts_of`). -/
theorem wrap_accepts_prog (dec : Prog) (n : ℕ) (x y a b : BitStr) :
    (wrap U S (encode dec)).Accepts n x y a b ↔
      (x.length = S.dim n ∧ y.length = S.dim n ∧
        ∃ t, dec.Runs (encode (n, x, y, a, b)) (encode true) t) := by
  rw [wrap_accepts]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun ⟨t, h⟩ => ?_, fun ⟨t, h⟩ => ?_⟩
  · exact U.halts_of dec _ _ _ h
  · obtain ⟨t', -, h'⟩ := U.time_le dec _ _ t h
    exact ⟨t', h'⟩

/-- The wrapped decider accepts only questions of the sampler's dimension: the one structural
requirement of `def:normal-verifier`. -/
theorem wrap_accepts_length (n : ℕ) (x y a b : BitStr)
    (h : (wrap U S decD).Accepts n x y a b) : x.length = S.dim n ∧ y.length = S.dim n :=
  ⟨((wrap_accepts U S decD n x y a b).1 h).1, ((wrap_accepts U S decD n x y a b).1 h).2.1⟩

end Decider

namespace Verifier

open Cost

/-- **The verifier a pair `(S, d)` denotes**: the sampler `S`, and the datum `d` — the string's
decider, run by the universal machine — wrapped in the question-length check. Every pair
denotes one, well formed or not. -/
def ofSamplerDeciderD {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ) (decD : Data) :
    Verifier ℓ where
  sampler := S
  decider := Decider.wrap U S decD
  accepts_length n x y a b h := Decider.wrap_accepts_length U S decD n x y a b h

/-- The verifier a pair `(S, 𝒟)` of a sampler and a decider *program* denotes:
`ofSamplerDeciderD` at the program's encoding. -/
def ofSamplerDecider {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ) (dec : Prog) :
    Verifier ℓ :=
  ofSamplerDeciderD U S (encode dec)

variable {ℓ : ℕ} (U : UniversalMachine) (S : CL.Sampler ℓ) (decD : Data) (dec : Prog)

@[simp] theorem ofSamplerDeciderD_sampler : (ofSamplerDeciderD U S decD).sampler = S := rfl

@[simp] theorem ofSamplerDecider_sampler : (ofSamplerDecider U S dec).sampler = S := rfl

theorem ofSamplerDeciderD_accepts (n : ℕ) (x y a b : BitStr) :
    (ofSamplerDeciderD U S decD).decider.Accepts n x y a b ↔
      (x.length = S.dim n ∧ y.length = S.dim n ∧
        ∃ t, U.univ.Runs (.cons decD (encode (n, x, y, a, b))) (encode true) t) :=
  Decider.wrap_accepts U S decD n x y a b

theorem ofSamplerDecider_accepts (n : ℕ) (x y a b : BitStr) :
    (ofSamplerDecider U S dec).decider.Accepts n x y a b ↔
      (x.length = S.dim n ∧ y.length = S.dim n ∧
        ∃ t, dec.Runs (encode (n, x, y, a, b)) (encode true) t) :=
  Decider.wrap_accepts_prog U S dec n x y a b

end Verifier

namespace Cost.Prog

open Cost Data

/-! ## The wrapper at the level of data

`Decider.wrap` is what `Verifier.IsBounded` bounds, and it is therefore what a tabulation has
to run: the bound says nothing about the *inner* decider, the datum the string carries, since
`UniversalMachine.halts_of` produces a run with no bound on its cost. So the tabulation needs
`encode (wrapCore univ sampProg decD)` as a primitive recursive function of the encoded
sampler program and the datum — which it can be, because `wrapCore` mentions the sampler
program only under `Prog.const (encode ·)` and the datum only under `Prog.const`.

`ProgD` is that mirror: the constructors of `Prog` at the level of `Data`, and the wrapper
rebuilt from them. Every `_eq` lemma is `rfl`, `Prog.toData` being structural, and
`dWrapCore_eq` is `rfl` too — nothing here is a second definition to keep in step with the
first, it is the same definition seen through the encoding. The existing `wrapCheck`,
`wrapHead`, `wrapTail`, `wrapCore` and everything proved about them are untouched.
-/

namespace ProgD
open Cost.Prog

def dV (i : ℕ) : Data := .cons (.ofNat 0) (.ofNat i)
def dNil : Data := .cons (.ofNat 1) .nil
def dC (h t : Data) : Data := .cons (.ofNat 2) (.cons h t)
def dE (i : ℕ) (n c : Data) : Data := .cons (.ofNat 3) (.cons (.ofNat i) (.cons n c))
def dL (e b : Data) : Data := .cons (.ofNat 4) (.cons e b)
def dK (d : Data) : Data := .cons (.ofNat 6) d

theorem primrec_dC : Primrec₂ dC :=
  (Data.primrec_cons.comp (Primrec.const (Data.ofNat 2))
    (Data.primrec_cons.comp Primrec.fst Primrec.snd)).to₂

theorem primrec_dL : Primrec₂ dL :=
  (Data.primrec_cons.comp (Primrec.const (Data.ofNat 4))
    (Data.primrec_cons.comp Primrec.fst Primrec.snd)).to₂

theorem primrec_dK : Primrec dK := Data.primrec_cons.comp (Primrec.const (Data.ofNat 6)) Primrec.id

theorem primrec_dE (i : ℕ) : Primrec₂ (dE i) :=
  (Data.primrec_cons.comp (Primrec.const (Data.ofNat 3))
    (Data.primrec_cons.comp (Primrec.const (Data.ofNat i))
      (Data.primrec_cons.comp Primrec.fst Primrec.snd))).to₂

/-! The wrapper, at the level of data. -/

def dWrapCheck (i j : ℕ) (c : Data) : Data :=
  dL (dL (dV i) (encode Prog.lenProg))
    (dL (dC (dV 0) (dV (j + 1)))
      (dL (dL (dV 0) (encode Prog.eqBitsProg)) (dE 0 dNil c)))

def dWrapTail (univ decD : Data) : Data := dL (dC (dK decD) (dV 19)) (dL (dV 0) univ)

def dWrapHead (univ sampD c : Data) : Data :=
  dE 0 dNil
    (dL (dC (dK sampD) (dC (dV 0) (dK (encode CL.Sampler.Query.dimension))))
      (dL (dL (dV 0) univ) (dL (dL (dV 0) (encode Prog.toUnaryProg)) c)))

def dWrapCore (univ sampD decD : Data) : Data :=
  dWrapHead univ sampD (dE 4 dNil (dE 1 dNil
    (dWrapCheck 2 4 (dWrapCheck 5 9 (dWrapTail univ decD)))))

theorem dWrapCore_eq (univ sampProg : Prog) (decD : Data) :
    dWrapCore (encode univ) (encode sampProg) decD
      = encode (Prog.wrapCore univ sampProg decD) := rfl

theorem primrec_dWrapCheck (i j : ℕ) : Primrec (dWrapCheck i j) :=
  (primrec_dL.comp (Primrec.const _)
    (primrec_dL.comp (Primrec.const _)
      (primrec_dL.comp (Primrec.const _) ((primrec_dE 0).comp (Primrec.const dNil) Primrec.id))))

theorem primrec_dWrapTail (univ : Data) : Primrec (dWrapTail univ) :=
  primrec_dL.comp (primrec_dC.comp (primrec_dK.comp Primrec.id) (Primrec.const (dV 19)))
    (Primrec.const (dL (dV 0) univ))

theorem primrec_dWrapCore (univ : Data) : Primrec₂ (dWrapCore univ) := by
  have hhead : Primrec₂ fun sampD c : Data => dWrapHead univ sampD c :=
    ((primrec_dE 0).comp (Primrec.const dNil)
      (primrec_dL.comp
        (primrec_dC.comp (primrec_dK.comp Primrec.fst)
          (Primrec.const (dC (dV 0) (dK (encode CL.Sampler.Query.dimension)))))
        (primrec_dL.comp (Primrec.const (dL (dV 0) univ))
          (primrec_dL.comp (Primrec.const (dL (dV 0) (encode Prog.toUnaryProg)))
            Primrec.snd)))).to₂
  exact (hhead.comp Primrec.fst
    ((primrec_dE 4).comp (Primrec.const dNil)
      ((primrec_dE 1).comp (Primrec.const dNil)
        ((primrec_dWrapCheck 2 4).comp ((primrec_dWrapCheck 5 9).comp
          ((primrec_dWrapTail univ).comp Primrec.snd)))))).to₂

end ProgD

end Cost.Prog

end MIPRE

end

/- MIPRE.Foundations.Halting.Enumerate -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Enumerating the questions and the answers of `𝒱_n`

The tabulation of `𝒱_n` as a game description (blueprint `def:game-description`,
`rem:compression-abstract`) indexes the questions and the answers by `Fin (nX + 1)` and
`Fin (nA + 1)`. This file provides the two indexings, explicitly and computably, together with
the agreement of the tabulated value with `val*`.

* `Data.bitStrsOfLen k` and `Data.bitStrsLE T`: the bit strings of length exactly `k`, and of
  length at most `T`, without repetition (`nodup_bitStrsLE`, `mem_bitStrsLE`); the second has
  `2 ^ (T + 1) - 1` entries.
* `Verifier.answerList T` and `Verifier.answerEquiv T : Fin (answerList T).length ≃ Answers T`:
  the answer alphabet, enumerated.
* `Verifier.questionEquiv s : Fin (2 ^ s) ≃ (Fin s → CL.𝔽₂)`: the question alphabet, from
  Mathlib's `finFunctionFinEquiv` (`𝔽₂ = ZMod 2` is `Fin 2`).
* `Verifier.quantumValue_toGame_eq_valStar`: a game description whose distribution and decision
  predicate match `𝒱_n` along these indexings has `val*(G) = val*(𝒱_n)`. This is the bridge
  `rem:compression-abstract` needs between the criterion's semidecision procedure, which runs on
  game descriptions (`lem:value-lower-approx`), and the verifiers of the pipeline.

What is still owed is the *computation* of such a description from an `n`-bounded verifier —
running the sampler on every point of `𝔽₂^{s(n)}` to count the question weights, and the decider
under its budget to fill in the acceptance table (`planning/formalization-plan.md`, H4).
-/

namespace MIPRE

open Cost

namespace Cost.Data

/-- The bit strings of length exactly `k`. -/
def bitStrsOfLen : ℕ → List BitStr
  | 0 => [[]]
  | k + 1 => (bitStrsOfLen k).flatMap fun l => [false :: l, true :: l]

@[simp] theorem mem_bitStrsOfLen (k : ℕ) (l : BitStr) : l ∈ bitStrsOfLen k ↔ l.length = k := by
  induction k generalizing l with
  | zero => simp [bitStrsOfLen, List.length_eq_zero_iff]
  | succ k ih =>
    simp only [bitStrsOfLen, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨l', hl', rfl | rfl⟩ <;> simp [(ih l').1 hl']
    · intro hl
      cases l with
      | nil => simp at hl
      | cons c l =>
        refine ⟨l, (ih l).2 (by simpa using hl), ?_⟩
        cases c <;> simp

theorem nodup_bitStrsOfLen (k : ℕ) : (bitStrsOfLen k).Nodup := by
  induction k with
  | zero => simp [bitStrsOfLen]
  | succ k ih =>
    refine List.nodup_flatMap.2 ⟨?_, ?_⟩
    · intro l _
      simp
    · refine ih.pairwise_of_forall_ne fun l hl l' hl' hne => ?_
      simp only [List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
      rintro z (rfl | rfl) <;> rintro (h | h) <;> exact hne (by simp_all)

@[simp] theorem length_bitStrsOfLen (k : ℕ) : (bitStrsOfLen k).length = 2 ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [bitStrsOfLen, List.length_flatMap, List.map_const', List.sum_replicate,
      smul_eq_mul, ih, List.length_cons, List.length_nil]
    ring

/-- The bit strings of length at most `T`. -/
def bitStrsLE (T : ℕ) : List BitStr := (List.range (T + 1)).flatMap bitStrsOfLen

@[simp] theorem mem_bitStrsLE (T : ℕ) (l : BitStr) : l ∈ bitStrsLE T ↔ l.length ≤ T := by
  simp only [bitStrsLE, List.mem_flatMap, List.mem_range, mem_bitStrsOfLen]
  constructor
  · rintro ⟨k, hk, rfl⟩; omega
  · intro h; exact ⟨l.length, by omega, rfl⟩

theorem nodup_bitStrsLE (T : ℕ) : (bitStrsLE T).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun k _ => nodup_bitStrsOfLen k, ?_⟩
  refine List.nodup_range.pairwise_of_forall_ne fun k _ k' _ hne => ?_
  simp only [List.disjoint_left, mem_bitStrsOfLen]
  rintro z rfl h
  exact hne h

/-! The two enumerations are primitive recursive: the tabulation of `MIPRE.Halting` walks both
of them, so both are on the critical path of `MIPRE.Halting.tab_computable`. -/

theorem primrec_bitStrsOfLen : Primrec Data.bitStrsOfLen := by
  have hstep : Primrec₂ fun (_ : Unit) (p : ℕ × List BitStr) =>
      p.2.flatMap fun l => [false :: l, true :: l] := by
    refine (Primrec.list_flatMap
      (f := fun q : Unit × ℕ × List BitStr => q.2.2)
      (g := fun _ (l : BitStr) => [false :: l, true :: l])
      (Primrec.snd.comp Primrec.snd) ?_).to₂
    have h1 : Primrec fun q : (Unit × ℕ × List BitStr) × BitStr => false :: q.2 :=
      Primrec.list_cons.comp (Primrec.const false) Primrec.snd
    have h2 : Primrec fun q : (Unit × ℕ × List BitStr) × BitStr => true :: q.2 :=
      Primrec.list_cons.comp (Primrec.const true) Primrec.snd
    exact (Primrec.list_cons.comp h1
      (Primrec.list_cons.comp h2 (Primrec.const ([] : List BitStr)))).to₂
  have h := Primrec.nat_rec' (f := fun n : ℕ => n) (g := fun _ : ℕ => [([] : BitStr)])
    Primrec.id (Primrec.const _) (hstep.comp (Primrec.const ()) Primrec.snd).to₂
  refine h.of_eq fun k => ?_
  induction k with
  | zero => rfl
  | succ k ih => rw [Data.bitStrsOfLen, ← ih]

theorem primrec_bitStrsLE : Primrec Data.bitStrsLE :=
  Primrec.list_flatMap (Primrec.list_range.comp (Primrec.succ))
    (primrec_bitStrsOfLen.comp Primrec.snd).to₂

theorem length_bitStrsLE_pos (T : ℕ) : 0 < (bitStrsLE T).length :=
  List.length_pos_iff.2 fun h => by
    have := (mem_bitStrsLE T []).2 (Nat.zero_le T)
    rw [h] at this
    simp at this

end Cost.Data

namespace Verifier

open Cost Cost.Data

/-! ## The answer alphabet -/

/-- A bit string as an answer of length at most `T`, by truncation (the identity on the
strings that already fit). -/
def toAnswer (T : ℕ) (l : BitStr) : Answers T :=
  ⟨l.take T, by rw [List.length_take]; exact Nat.min_le_left _ _⟩

@[simp] theorem toAnswer_val (T : ℕ) (a : Answers T) : toAnswer T a.1 = a :=
  Subtype.ext (List.take_of_length_le a.2)

/-- The answers of length at most `T`, enumerated. -/
def answerList (T : ℕ) : List (Answers T) := (bitStrsLE T).map (toAnswer T)

@[simp] theorem mem_answerList (T : ℕ) (a : Answers T) : a ∈ answerList T := by
  rw [answerList, List.mem_map]
  exact ⟨a.1, (mem_bitStrsLE T a.1).2 a.2, toAnswer_val T a⟩

theorem nodup_answerList (T : ℕ) : (answerList T).Nodup := by
  refine (nodup_bitStrsLE T).map_on fun l hl l' hl' h => ?_
  have e : l.take T = l'.take T := congrArg Subtype.val h
  rwa [List.take_of_length_le ((mem_bitStrsLE T l).1 hl),
    List.take_of_length_le ((mem_bitStrsLE T l').1 hl')] at e

/-- The answer alphabet, indexed. -/
noncomputable def answerEquiv (T : ℕ) : Fin (answerList T).length ≃ Answers T :=
  List.Nodup.getEquivOfForallMemList _ (nodup_answerList T) (mem_answerList T)

/-! ## The question alphabet -/

/-- The question alphabet `𝔽₂^s`, indexed: `𝔽₂` is `ZMod 2`, which is `Fin 2`. -/
def questionEquiv (s : ℕ) : Fin (2 ^ s) ≃ (Fin s → CL.𝔽₂) :=
  (finFunctionFinEquiv (m := 2) (n := s)).symm

/-! ## The agreement of the tabulated value with `val*` -/

open HaltingGameValue (GameData)

/-- **A game description can match `𝒱_n` only if `𝒱_n` is synchronous.** `GameData.game`
rejects unequal answers at equal questions by construction (`GameData.game_D`), whatever the
acceptance table holds, while `Verifier.game` accepts exactly what the decider accepts. So the
`hD` of `quantumValue_toGame_eq_valStar` below forces the decider to reject those tuples --- for
every question and every pair of in-range answers.

This is what rules the *un-doubled* bridges out of the halting reduction. Every statement
whose `hD` matches a description against `V.game n T` --- `quantumValue_toGame_eq_valStar`
below, and `gameValue_toGame_le_of_valStar_le` of `Foundations/SyncTransport.lean` --- is
satisfiable only at a verifier synchronous at `n`, while their hypotheses mention no
synchronicity, so it is forced on them anyway. (Three un-doubled completeness bridges once sat
beside them; they went when `HasPerfectPCC` moved to the doubled game, issue #77.) `IsBounded n` does not supply it (the
wrapper of `Decider.wrap` enforces `accepts_length` and nothing else), and neither does
`MIPRE.Halting.classB`, which is the class the soundness branch of the halting reduction runs
in. That is why `Foundations/GameDouble.lean` and the `_doubled` bridges beside them exist:
`MIPRE.Halting.tab_match` matches `(Vof G U x).doubledGame`, whose distribution puts no weight
on the diagonal, and asks the verifier for no synchronicity at all.

Nothing consumes this lemma, and that is deliberate: it is the machine-checked form of the
obstruction, so that a match stated against `V.game n T` again --- the shape an earlier
`tab_match` had, with the `IsSynchronousAt n` hypothesis it needed --- can be met with it
rather than with a commit message. -/
theorem isSynchronousAt_of_game_matches {ℓ : ℕ} (V : Verifier ℓ) (n T : ℕ) (g : GameData)
    (eX : Fin (g.nX + 1) ≃ V.Questions n) (eA : Fin (g.nA + 1) ≃ Answers T)
    (hD : ∀ i j k l, g.game.D i j k l = (V.game n T).D (eX i) (eX j) (eA k) (eA l))
    (q : V.Questions n) (a b : Answers T) (hab : a ≠ b) :
    ¬ V.decider.Accepts n (CL.toBits q) (CL.toBits q) a.1 b.1 := by
  have h := hD (eX.symm q) (eX.symm q) (eA.symm a) (eA.symm b)
  rw [GameData.game_D] at h
  simp only [Equiv.apply_symm_apply] at h
  have hne : eA.symm a ≠ eA.symm b := fun hc => hab (by simpa using congrArg eA hc)
  rw [if_pos ⟨trivial, hne⟩] at h
  have hfalse : (V.game n T).D q q a b = false := h.symm
  simpa [Verifier.game] using hfalse

/-- **The bridge to game descriptions.** A game description whose question distribution and
decision predicate match those of `𝒱_n` along the two indexings has the same quantum value.
The semidecision procedure of `lem:value-lower-approx` runs on game descriptions, and this is
what carries its verdict back to the verifier. -/
theorem quantumValue_toGame_eq_valStar {ℓ : ℕ} (V : Verifier ℓ) (n T : ℕ) (g : GameData)
    (eX : Fin (g.nX + 1) ≃ V.Questions n) (eA : Fin (g.nA + 1) ≃ Answers T)
    (hμ : ∀ i j, g.game.μ i j = V.sampler.dist n (eX i) (eX j))
    (hD : ∀ i j k l, g.game.D i j k l = (V.game n T).D (eX i) (eX j) (eA k) (eA l)) :
    quantumValue g.game = V.valStar n T :=
  quantumValue_eq_of_equiv (V.game n T) g.game eX eX eA eA hμ hD

/-! ## The shape of the semidecision procedure -/

/-- **The complement of the class `B`**, as the criterion's semidecider has to see it: either
the verifier is not `n`-bounded — witnessed by a single input whose run exceeds the budget, so
a search — or its value at index `n` exceeds `1/2`, which is the `val*` half of
`lem:value-lower-approx` on the tabulation. Neither disjunct decides `n`-boundedness, which is
`Π₁`; the point of the disjunction is that it does not have to. -/
theorem not_inClassB_iff {ℓ : ℕ} (V : Verifier ℓ) (ω : ValueModel) (n T : ℕ) :
    ¬ V.InClassB ω n T ↔
      (¬ V.IsBounded n ∨ ¬ V.RejectsLong n T ∨ 1 / 2 < V.val ω n T) := by
  rw [InClassB, not_and_or, not_and_or, not_le]

end Verifier

end MIPRE

end

/- MIPRE.Foundations.Halting.Tabulate -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Deciding acceptance under a time bound

The first half of obligation **O2** (blueprint `rem:compression-abstract`, item 3): the
acceptance table of the tabulated game. Filling it in needs `Decider.Accepts` — a `Σ₁`
statement, `∃ t, prog.Runs …` — to be *decided*, and that is exactly what `n`-boundedness
buys: the bound supplies a budget within which the decider must halt, so one budgeted run
settles the question (`Machine.runForD`).

* `Decider.acceptBudget`: the budget `T · (|d| + 1) ^ k` the bound gives at index `n` on the
  tuple `(x, y, a, b)`, read off the shape of `Decider.TimeBoundAt`.
* `Decider.accepts_iff_runForD`: for a decider obeying that bound, acceptance is one budgeted
  run returning `encode true`.
* `Decider.decidableAccepts` and `Verifier.decidableAccepts`: the resulting decision
  procedures, and `Verifier.accepts_iff_runForD` for the verifier a string denotes, where the
  bound comes from `Verifier.IsBounded`.

The other half of the tabulation is the question distribution, and the rest of this file is
what a `GameData` needs for it. `CL.Sampler.queryUnder` runs one sampler query under the same
kind of budget; `Verifier.bitsToIdx` turns the bit string a query returns into the number a
`GameData` names its questions by, and agrees with `Verifier.questionEquiv`; and
`Verifier.weightList` is the weight list itself — one entry of weight `1` for each point of
`𝔽₂^{s(n)}`, at the index pair its two marginals land on. Its `questionWeight` is then the
number of points landing on a given pair and its `totalWeight` is `2 ^ s(n)`, which is exactly
the quotient `CL.clDist` is: `length_filter_bitStrsOfLen` is the bridge, the bit strings of
length `s` being the vectors of `𝔽₂^s`.

`Verifier.answerEquiv_symm_val` is the same service on the answer side: an answer's index is
its position among the bit strings of length at most `T`, the enumeration `answerList` being
`bitStrsLE` mapped by a truncation that is the identity on them.

`Verifier.accListW` is then the acceptance table: the index tuples of the answer tuples a
predicate accepts, enumerated over the two alphabets, with `mem_accListW_iff` saying exactly
what is in it. It takes the two question indexings `fA`, `fB` as parameters, because the
tabulation tags Alice's question differently from Bob's; `Verifier.accList` is the case
`fA = fB = bitsToIdx` and is the same list definitionally, so nothing
downstream of the old name changed. `bitsToIdx_injOn` is what lets a tuple be read back — the
index of a question determines it, among the strings of a fixed length — and `tagEquiv` is the
tagged alphabet it supports: a tag bit and a point of `𝔽₂^s` packed into one index by
*prepending* the tag, so that `bitsToIdx_lt` and `bitsToIdx_injOn` apply verbatim at `s + 1`.

`MIPRE.Halting.tabOf` at the end assembles all of it: the `GameData` two encoded programs and
five numbers describe, with `primrec_tabOf` its computability. Plain data and not a verifier,
because a `Verifier` is a structure carrying proofs and so is not the sort of thing a `Primrec`
statement can mention; the bridge back to the verifier those parameters came from is in
`Halting/Instantiation.lean`.

Nothing here is efficient and nothing needs to be: the tabulation is a computable map, not a
polynomial-time one. The budget is not one number: the two sampler runs take theirs as the
parameters `B`, `k`, so that a caller can pass the sampler's own time bound, while `accOf`
alone runs at the `n ^ n` that the verifier's `n`-boundedness supplies.
-/

namespace MIPRE

open Cost
open HaltingGameValue (GameData)

namespace Decider

variable (D : Decider)

/-- The budget the time bound `TimeBoundAt n T k` gives on the tuple `(x, y, a, b)`: the
decider's input is `cons (encode n) (encode (x, y, a, b))`, and the bound is `T` times the
`k`-th power of one more than the size of the second component. -/
def acceptBudget (T k : ℕ) (x y a b : BitStr) : ℕ :=
  T * ((encode (x, y, a, b) : Data).size + 1) ^ k

/-- **Acceptance under a time bound is one budgeted run.** -/
theorem accepts_iff_runForD {n T k : ℕ} (hb : D.TimeBoundAt n T k) (x y a b : BitStr) :
    D.Accepts n x y a b ↔
      Machine.runForD (encode D.prog) (encode (n, x, y, a, b))
        (acceptBudget T k x y a b) = some (encode true) :=
  (Machine.runForD_eq_some_iff (hb (encode (x, y, a, b)))).symm

/-- Hence acceptance is decidable, for a decider that obeys a time bound at the index. -/
def decidableAccepts {n T k : ℕ} (hb : D.TimeBoundAt n T k) (x y a b : BitStr) :
    Decidable (D.Accepts n x y a b) :=
  decidable_of_iff _ (D.accepts_iff_runForD hb x y a b).symm

end Decider

namespace Verifier

variable {ℓ : ℕ} (V : Verifier ℓ)

/-- **Acceptance by an `n`-bounded verifier is one budgeted run**, at the budget its own
`λ`-boundedness supplies. This is what fills in the acceptance table of the tabulation. -/
theorem accepts_iff_runForD {n : ℕ} (hb : V.IsBounded n) (hn : 2 ≤ n) (x y a b : BitStr) :
    V.decider.Accepts n x y a b ↔
      Machine.runForD (encode V.decider.prog) (encode (n, x, y, a, b))
        (Decider.acceptBudget (n ^ n) n x y a b) = some (encode true) :=
  V.decider.accepts_iff_runForD (hb.1 n hn).2.2 x y a b

/-- Hence acceptance by an `n`-bounded verifier is decidable. -/
def decidableAccepts {n : ℕ} (hb : V.IsBounded n) (hn : 2 ≤ n) (x y a b : BitStr) :
    Decidable (V.decider.Accepts n x y a b) :=
  V.decider.decidableAccepts (hb.1 n hn).2.2 x y a b

end Verifier

/-! ## Sampler queries under the budget -/

namespace CL.Sampler

variable {ℓ : ℕ} (S : CL.Sampler ℓ)

/-- One query to the sampler, run under the budget its time bound supplies. The sampler is
required to halt on *every* input of the form `(n, …)`, so this is total wherever the bound
holds. -/
def queryUnder (T k n : ℕ) (q : Query) : Option Data :=
  Machine.runForD (encode S.prog) (encode (n, q)) (T * ((encode q : Data).size + 1) ^ k)

/-- Under the bound, a budgeted query returns exactly what the sampler's correctness clauses
say it returns. -/
theorem queryUnder_eq {n T k : ℕ} (hb : S.TimeBoundAt n T k) {q : Query} {r : Data} {t : ℕ}
    (h : S.prog.Runs (encode (n, q)) r t) : S.queryUnder T k n q = some r := by
  obtain ⟨r₀, t₀, ht₀, h₀⟩ := hb (encode q)
  obtain ⟨rfl, -⟩ := h₀.deterministic h
  exact Machine.runForD_eq_some h₀ ht₀

/-- The dimension query. -/
theorem queryUnder_dimension {n T k : ℕ} (hb : S.TimeBoundAt n T k) :
    S.queryUnder T k n Query.dimension = some (encode (S.dim n)) :=
  let ⟨_, h⟩ := S.runs_dimension n; S.queryUnder_eq hb h

/-- **The marginal at the top level is the CL function itself** (`CLFun.truncate_self`), so one
budgeted `marginal` query at level `ℓ` computes `L^w(z)` — which is what the question weights
of the tabulated game are counted from. -/
theorem queryUnder_marginal {n T k : ℕ} (hb : S.TimeBoundAt n T k) (hl : 1 ≤ ℓ) (w : Player)
    (z : BitStr) (hz : z.length = S.dim n) :
    S.queryUnder T k n (Query.marginal w ℓ z)
      = some (encode (toBits ((S.cl n w).eval (ofBits (S.dim n) z)))) := by
  obtain ⟨t, h⟩ := S.runs_marginal n w ℓ z hl le_rfl hz
  rw [CLFun.truncate_self] at h
  exact S.queryUnder_eq hb h

/-- A marginal query with the player and the level fixed is a primitive recursive function of
the point queried: a query is its tuple, encoded, and `marginal w j z` is `(1, w, j, z, [])`,
so with `w` and `j` literal only `encode z` varies. -/
theorem primrec_encode_marginal (w : Player) (j : ℕ) :
    Primrec fun z : BitStr => (encode (Query.marginal w j z) : Data) := by
  have h : ∀ z : BitStr, (encode (Query.marginal w j z) : Data)
      = Data.cons (encode (1 : ℕ)) (Data.cons (encode w)
          (Data.cons (encode j) (Data.cons (encode z) (encode ([] : BitStr))))) := fun _ => rfl
  refine (Data.primrec_cons.comp (Primrec.const _)
    (Data.primrec_cons.comp (Primrec.const _)
      (Data.primrec_cons.comp (Primrec.const _)
        (Data.primrec_cons.comp Cost.primrec_encode_bitStr (Primrec.const _))))).of_eq
    fun z => (h z).symm

end CL.Sampler

/-! ## Questions as numbers -/

namespace Verifier

/-- The index of a bit string: the number whose binary digits it is, least significant first.
This is the `ℕ`-level form of `Verifier.questionEquiv`, and it is what the tabulation can
actually compute with — the question alphabet of a `GameData` is `Fin (nX + 1)`, so every
question reached by a sampler query has to be turned into a number. -/
def bitsToIdx : BitStr → ℕ
  | [] => 0
  | b :: l => (if b then 1 else 0) + 2 * bitsToIdx l

@[simp] theorem bitsToIdx_nil : bitsToIdx [] = 0 := rfl

@[simp] theorem bitsToIdx_cons (b : Bool) (l : BitStr) :
    bitsToIdx (b :: l) = (if b then 1 else 0) + 2 * bitsToIdx l := rfl

theorem bitsToIdx_ofFn {s : ℕ} (f : Fin s → Bool) :
    bitsToIdx (List.ofFn f) = ∑ i : Fin s, (if f i then 1 else 0) * 2 ^ (i : ℕ) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [List.ofFn_succ, bitsToIdx_cons, ih, Fin.sum_univ_succ, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by simp) (Finset.sum_congr rfl fun i _ => ?_)
    rw [Fin.val_succ, pow_succ]
    ring

/-- The `Fin 2` form, where `finFunctionFinEquiv` is literally applicable: `CL.𝔽₂` is `ZMod 2`,
which reduces to `Fin 2` but does not unify with it at the transparency `rw` uses. -/
theorem bitsToIdx_ofFn_fin2 {s : ℕ} (w : Fin s → Fin 2) :
    bitsToIdx (List.ofFn fun i => decide (w i = 1)) = (finFunctionFinEquiv w : ℕ) := by
  rw [bitsToIdx_ofFn, finFunctionFinEquiv_apply]
  refine Finset.sum_congr rfl fun i _ => congrArg₂ (· * ·) ?_ rfl
  revert i
  suffices h : ∀ a : Fin 2, (if decide (a = 1) then 1 else 0) = (a : ℕ) from fun i _ => h (w i)
  decide

/-- **The index of a question is the number its bit string denotes.** This is what lets the
tabulation name questions by numbers while the value agreement is read along
`questionEquiv`. -/
@[simp] theorem questionEquiv_symm_val {s : ℕ} (v : Fin s → CL.𝔽₂) :
    (((questionEquiv s).symm v : Fin (2 ^ s)) : ℕ) = bitsToIdx (CL.toBits v) :=
  (bitsToIdx_ofFn_fin2 v).symm

@[simp] theorem bitsToIdx_toBits_questionEquiv {s : ℕ} (i : Fin (2 ^ s)) :
    bitsToIdx (CL.toBits (questionEquiv s i)) = (i : ℕ) := by
  rw [← questionEquiv_symm_val, Equiv.symm_apply_apply]

/-! ## The question weights -/

/-- The index of a bit string is below `2 ^ its length`. -/
theorem bitsToIdx_lt (l : BitStr) : bitsToIdx l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih => rw [bitsToIdx_cons, List.length_cons, pow_succ]; split <;> omega

theorem primrec_bitsToIdx : Primrec bitsToIdx := by
  have key : ∀ l : BitStr, bitsToIdx l = l.foldr (fun b m => (if b then 1 else 0) + 2 * m) 0 := by
    intro l; induction l with
    | nil => rfl
    | cons b l ih => rw [bitsToIdx_cons, ih, List.foldr_cons]
  have h1 : Primrec fun q : BitStr × (Bool × ℕ) => (if q.2.1 then 1 else 0) + 2 * q.2.2 :=
    Primrec.nat_add.comp
      (Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const 1) (Primrec.const 0))
      (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldr Primrec.id (Primrec.const 0) h1.to₂).of_eq fun l => (key l).symm

/-- **The weight list of a tabulation**: one entry of weight `1` for each point of `𝔽₂^s`, at
the index pair its two marginals land on. -/
def weightList (s : ℕ) (fA fB : BitStr → ℕ) : List (ℕ × ℕ × ℕ) :=
  (Data.bitStrsOfLen s).map fun z => (fA z, fB z, 1)

theorem questionWeight_weightList (nX nA s : ℕ) (fA fB : BitStr → ℕ)
    (acc : List (ℕ × ℕ × ℕ × ℕ)) (i j : ℕ) :
    (GameData.mk nX nA (weightList s fA fB) acc).questionWeight i j =
      ((Data.bitStrsOfLen s).filter fun z => decide (fA z = i ∧ fB z = j)).length := by
  show ((((weightList s fA fB).filter fun t => decide (t.1 = i ∧ t.2.1 = j)).map
    fun t => t.2.2).sum) = _
  rw [weightList, List.filter_map, List.map_map]
  simp [Function.comp_def]

/-- Every point of `𝔽₂^s` is counted once, so the total weight is `2 ^ s`. -/
theorem sum_filter_length {N : ℕ} (fA fB : BitStr → ℕ) (l : List BitStr)
    (hA : ∀ z ∈ l, fA z < N) (hB : ∀ z ∈ l, fB z < N) :
    ∑ x : Fin N, ∑ y : Fin N,
      (l.filter fun z => decide (fA z = x.val ∧ fB z = y.val)).length = l.length := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hAz : fA z < N := hA z (by simp)
    have hBz : fB z < N := hB z (by simp)
    have hstep : ∀ x y : Fin N,
        ((z :: l).filter fun w => decide (fA w = x.val ∧ fB w = y.val)).length =
          (if fA z = x.val ∧ fB z = y.val then 1 else 0) +
            (l.filter fun w => decide (fA w = x.val ∧ fB w = y.val)).length := by
      intro x y
      rw [List.filter_cons]
      by_cases h : fA z = x.val ∧ fB z = y.val
      · rw [if_pos (by simpa using h), List.length_cons, if_pos h]; omega
      · rw [if_neg (by simpa using h), if_neg h]; omega
    simp only [hstep, Finset.sum_add_distrib]
    rw [ih (fun w hw => hA w (by simp [hw])) (fun w hw => hB w (by simp [hw])),
      List.length_cons]
    have hone : ∑ x : Fin N, ∑ y : Fin N,
        (if fA z = x.val ∧ fB z = y.val then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (⟨fA z, hAz⟩ : Fin N)]
      · rw [Finset.sum_eq_single (⟨fB z, hBz⟩ : Fin N)]
        · simp
        · intro b _ hb
          exact if_neg fun h => hb (Fin.ext h.2.symm)
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => if_neg fun h => ha (Fin.ext h.1.symm)
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    omega

/-- The total weight of the list is `2 ^ s`: every point of `𝔽₂^s` contributes `1`, and the
index pairs it can land on are all in range. That denominator is exactly the one `CL.clDist`
divides by. -/
theorem totalWeight_weightList (nX nA s : ℕ) (fA fB : BitStr → ℕ)
    (acc : List (ℕ × ℕ × ℕ × ℕ))
    (hA : ∀ z ∈ Data.bitStrsOfLen s, fA z < nX + 1)
    (hB : ∀ z ∈ Data.bitStrsOfLen s, fB z < nX + 1) :
    (GameData.mk nX nA (weightList s fA fB) acc).totalWeight = 2 ^ s := by
  show ∑ x : Fin (nX + 1), ∑ y : Fin (nX + 1),
    (GameData.mk nX nA (weightList s fA fB) acc).questionWeight x.val y.val = _
  simp only [questionWeight_weightList]
  rw [sum_filter_length fA fB _ hA hB, Data.length_bitStrsOfLen]

/-- **Counting over `𝔽₂^s` by enumerating bit strings.** The bit strings of length `s` are the
vectors of `𝔽₂^s`, so a count over one is a count over the other — which is what turns the
tabulation's weight list into the numerator of `CL.clDist`. -/
theorem length_filter_bitStrsOfLen {s : ℕ} (P : (Fin s → CL.𝔽₂) → Bool) :
    ((Data.bitStrsOfLen s).filter fun z => P (CL.ofBits s z)).length
      = (Finset.univ.filter fun v : Fin s → CL.𝔽₂ => P v = true).card := by
  classical
  have hinj : ∀ z ∈ Data.bitStrsOfLen s, ∀ z' ∈ Data.bitStrsOfLen s,
      CL.ofBits s z = CL.ofBits s z' → z = z' := by
    intro z hz z' hz' h
    rw [← CL.toBits_ofBits ((Data.mem_bitStrsOfLen s z).1 hz),
      ← CL.toBits_ofBits ((Data.mem_bitStrsOfLen s z').1 hz'), h]
  have hnd : ((Data.bitStrsOfLen s).map (CL.ofBits s)).Nodup :=
    (Data.nodup_bitStrsOfLen s).map_on hinj
  have huniv : ((Data.bitStrsOfLen s).map (CL.ofBits s)).toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun v => List.mem_toFinset.2
      (List.mem_map.2 ⟨CL.toBits v, (Data.mem_bitStrsOfLen s _).2 (by simp), by simp⟩)
  have key : (((Data.bitStrsOfLen s).map (CL.ofBits s)).filter P).length
      = ((Data.bitStrsOfLen s).filter fun z => P (CL.ofBits s z)).length := by
    rw [List.filter_map, List.length_map]; rfl
  rw [← key, ← List.toFinset_card_of_nodup (hnd.filter _), List.toFinset_filter, huniv]

/-! ## Answers as numbers -/

/-- The index of a mapped element, when the map is injective on the list. -/
theorem idxOf_map_of_injOn {α β : Type*} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]
    (f : α → β) (l : List α) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) {x : α} (hx : x ∈ l) :
    (l.map f).idxOf (f x) = l.idxOf x := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    by_cases hax : a = x
    · subst hax; simp
    · have hne : f a ≠ f x := fun h => hax (hinj a (by simp) x (by simp [hx]) h)
      have hxl : x ∈ l := by
        rcases List.mem_cons.1 hx with h | h
        · exact absurd h.symm hax
        · exact h
      rw [List.map_cons, List.idxOf_cons_ne _ hne, List.idxOf_cons_ne _ hax,
        ih (fun u hu v hv h => hinj u (by simp [hu]) v (by simp [hv]) h) hxl]

/-- The answers of length at most `T` are indexed by their position among the bit strings of
length at most `T`: the enumeration `answerList` is `bitStrsLE` mapped by truncation, which is
the identity on those strings. -/
theorem answerEquiv_symm_val (T : ℕ) (a : Answers T) :
    (((answerEquiv T).symm a : Fin (answerList T).length) : ℕ) = (Data.bitStrsLE T).idxOf a.1 := by
  have hinj : ∀ x ∈ Data.bitStrsLE T, ∀ y ∈ Data.bitStrsLE T,
      toAnswer T x = toAnswer T y → x = y := by
    intro x hx y hy h
    have ex : x.take T = x := List.take_of_length_le ((Data.mem_bitStrsLE T x).1 hx)
    have ey : y.take T = y := List.take_of_length_le ((Data.mem_bitStrsLE T y).1 hy)
    rw [← ex, ← ey]
    exact congrArg Subtype.val h
  calc (((answerEquiv T).symm a : Fin (answerList T).length) : ℕ)
      = ((Data.bitStrsLE T).map (toAnswer T)).idxOf (toAnswer T a.1) := by
        rw [toAnswer_val]; rfl
    _ = (Data.bitStrsLE T).idxOf a.1 :=
        idxOf_map_of_injOn _ _ hinj ((Data.mem_bitStrsLE T a.1).2 a.2)

/-! ## The acceptance table -/

/-- `bitsToIdx` is injective on the bit strings of a fixed length: it is the binary expansion,
read through `questionEquiv`. -/
theorem bitsToIdx_injOn {s : ℕ} {x y : BitStr} (hx : x.length = s) (hy : y.length = s)
    (h : bitsToIdx x = bitsToIdx y) : x = y := by
  have hx' : CL.toBits (CL.ofBits s x) = x := CL.toBits_ofBits hx
  have hy' : CL.toBits (CL.ofBits s y) = y := CL.toBits_ofBits hy
  have := h
  rw [← hx', ← hy', ← questionEquiv_symm_val, ← questionEquiv_symm_val] at this
  rw [← hx', ← hy', (questionEquiv s).symm.injective (Fin.ext this)]

/-! ## The doubled question alphabet, indexed

A question of the doubled game is a tag bit and a point of `𝔽₂^s`. It is packed into one
number by **prepending the tag bit to the point's bit string**: the index of `(b, v)` is
`bitsToIdx (b :: CL.toBits v)`. Three things this packing buys, and they are the reason for
it:

* the packed index is `bitsToIdx` of a bit string of length `s + 1`, so `bitsToIdx_lt` bounds
  it by `2 ^ (s + 1)` and `bitsToIdx_injOn` — injectivity on strings of a *fixed length* —
  reads it back, both verbatim at `s + 1`;
* Alice's indices are even and Bob's odd, so the two copies are automatically disjoint;
* nothing else in the tabulation changes: the weight list still enumerates `𝔽₂^s`.
-/

/-- `CL.toBits` is injective: it is the binary expansion read by `questionEquiv`. -/
theorem toBits_injective (s : ℕ) :
    Function.Injective (CL.toBits (s := s)) := by
  intro v w h
  refine (questionEquiv s).symm.injective (Fin.ext ?_)
  rw [questionEquiv_symm_val, questionEquiv_symm_val, h]

/-- **The packing is injective, componentwise.** This is `bitsToIdx_injOn` at length `s + 1`,
which is why the tag is *prepended* rather than appended or added as an offset. -/
theorem bitsToIdx_cons_toBits_inj {s : ℕ} {b c : Bool} {v w : Fin s → CL.𝔽₂}
    (h : bitsToIdx (b :: CL.toBits v) = bitsToIdx (c :: CL.toBits w)) : b = c ∧ v = w := by
  have hlen : ∀ (d : Bool) (u : Fin s → CL.𝔽₂), (d :: CL.toBits u).length = s + 1 := by
    intro d u; simp
  obtain ⟨hb, hv⟩ := List.cons_eq_cons.mp (bitsToIdx_injOn (hlen b v) (hlen c w) h)
  exact ⟨hb, toBits_injective s hv⟩

theorem bitsToIdx_cons_toBits_eq_iff {s : ℕ} (b c : Bool) (v w : Fin s → CL.𝔽₂) :
    bitsToIdx (b :: CL.toBits v) = bitsToIdx (c :: CL.toBits w) ↔ b = c ∧ v = w :=
  ⟨bitsToIdx_cons_toBits_inj, fun h => by rw [h.1, h.2]⟩

/-- The packed index of a tagged question. -/
def tagIdx {s : ℕ} (p : Bool × (Fin s → CL.𝔽₂)) : Fin (2 ^ (s + 1)) :=
  ⟨bitsToIdx (p.1 :: CL.toBits p.2), by simpa using bitsToIdx_lt (p.1 :: CL.toBits p.2)⟩

theorem tagIdx_injective (s : ℕ) : Function.Injective (tagIdx (s := s)) := by
  rintro ⟨b, v⟩ ⟨c, w⟩ h
  obtain ⟨hb, hv⟩ := bitsToIdx_cons_toBits_inj (congrArg Fin.val h)
  exact Prod.ext hb hv

/-- **The doubled question alphabet.** -/
noncomputable def tagEquiv (s : ℕ) : Bool × (Fin s → CL.𝔽₂) ≃ Fin (2 ^ (s + 1)) :=
  Equiv.ofBijective tagIdx
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨tagIdx_injective s, by
      simp [Fintype.card_prod, pow_succ, mul_comm]⟩)

/-- **Reading a packed index back.** -/
theorem bitsToIdx_tagEquiv_symm (s : ℕ) (i : Fin (2 ^ (s + 1))) :
    bitsToIdx (((tagEquiv s).symm i).1 :: CL.toBits ((tagEquiv s).symm i).2) = (i : ℕ) :=
  congrArg Fin.val ((tagEquiv s).apply_symm_apply i)

@[simp] theorem tagEquiv_apply (s : ℕ) (p : Bool × (Fin s → CL.𝔽₂)) :
    ((tagEquiv s p : Fin (2 ^ (s + 1))) : ℕ) = bitsToIdx (p.1 :: CL.toBits p.2) := rfl

/-- **The acceptance table**: the index tuples of the answer tuples a predicate accepts,
enumerated over the two alphabets. -/
def accList (s T : ℕ) (acc? : BitStr → BitStr → BitStr → BitStr → Bool) :
    List (ℕ × ℕ × ℕ × ℕ) :=
  (Data.bitStrsOfLen s).flatMap fun x =>
    (Data.bitStrsOfLen s).flatMap fun y =>
      (Data.bitStrsLE T).flatMap fun a =>
        (Data.bitStrsLE T).filterMap fun b =>
          if acc? x y a b then
            some (bitsToIdx x, bitsToIdx y,
              (Data.bitStrsLE T).idxOf a, (Data.bitStrsLE T).idxOf b)
          else none

theorem mem_accList_iff {s T : ℕ} {acc? : BitStr → BitStr → BitStr → BitStr → Bool}
    {i j k l : ℕ} :
    (i, j, k, l) ∈ accList s T acc? ↔
      ∃ x ∈ Data.bitStrsOfLen s, ∃ y ∈ Data.bitStrsOfLen s,
        ∃ a ∈ Data.bitStrsLE T, ∃ b ∈ Data.bitStrsLE T,
          acc? x y a b = true ∧ i = bitsToIdx x ∧ j = bitsToIdx y ∧
            k = (Data.bitStrsLE T).idxOf a ∧ l = (Data.bitStrsLE T).idxOf b := by
  simp only [accList, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, y, hy, a, ha, b, hb, h⟩
    by_cases hc : acc? x y a b
    · rw [if_pos hc] at h
      obtain ⟨hi, hj, hk, hl⟩ : bitsToIdx x = i ∧ bitsToIdx y = j ∧
          (Data.bitStrsLE T).idxOf a = k ∧ (Data.bitStrsLE T).idxOf b = l := by simpa using h
      exact ⟨x, hx, y, hy, a, ha, b, hb, hc, hi.symm, hj.symm, hk.symm, hl.symm⟩
    · rw [if_neg hc] at h; exact absurd h (by simp)
  · rintro ⟨x, hx, y, hy, a, ha, b, hb, hc, rfl, rfl, rfl, rfl⟩
    exact ⟨x, hx, y, hy, a, ha, b, hb, by rw [if_pos hc]⟩

/-! ## The acceptance table is primitive recursive

Written as four nested `Primrec.list_flatMap` the proof diverges at `whnf`: each body carries
the accumulated parameter tuple and unification grows with it. Flattening the product *first*
makes every `flatMap` body a bare tuple constructor, and the table is then one `filterMap` over
the flat list (`accList_eq_filterMap`) — with `Verifier.accList` itself unchanged.
-/

/-- The four-fold product of the two enumerations, as one flat list. -/
def tuples (s T : ℕ) : List (BitStr × BitStr × BitStr × BitStr) :=
  (Data.bitStrsOfLen s).flatMap fun x =>
    (Data.bitStrsOfLen s).flatMap fun y =>
      (Data.bitStrsLE T).flatMap fun a =>
        (Data.bitStrsLE T).map fun b => (x, y, a, b)

theorem primrec_tuples : Primrec₂ tuples := by
  have h4 : Primrec fun q : ((((ℕ × ℕ) × BitStr) × BitStr) × BitStr) =>
      (Data.bitStrsLE q.1.1.1.2).map fun b => (q.1.1.2, q.1.2, q.2, b) := by
    refine Primrec.list_map
      (Data.primrec_bitStrsLE.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
      ?_
    have hx : Primrec fun r : ((((ℕ × ℕ) × BitStr) × BitStr) × BitStr) × BitStr =>
        r.1.1.1.2 := Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
    have hy : Primrec fun r : ((((ℕ × ℕ) × BitStr) × BitStr) × BitStr) × BitStr =>
        r.1.1.2 := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
    have ha : Primrec fun r : ((((ℕ × ℕ) × BitStr) × BitStr) × BitStr) × BitStr =>
        r.1.2 := Primrec.snd.comp Primrec.fst
    exact (hx.pair (hy.pair (ha.pair Primrec.snd))).to₂
  have h3 : Primrec fun q : (((ℕ × ℕ) × BitStr) × BitStr) =>
      (Data.bitStrsLE q.1.1.2).flatMap fun a =>
        (Data.bitStrsLE q.1.1.2).map fun b => (q.1.2, q.2, a, b) :=
    Primrec.list_flatMap
      (Data.primrec_bitStrsLE.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))) h4.to₂
  have h2 : Primrec fun q : ((ℕ × ℕ) × BitStr) =>
      (Data.bitStrsOfLen q.1.1).flatMap fun y =>
        (Data.bitStrsLE q.1.2).flatMap fun a =>
          (Data.bitStrsLE q.1.2).map fun b => (q.2, y, a, b) :=
    Primrec.list_flatMap (Data.primrec_bitStrsOfLen.comp (Primrec.fst.comp Primrec.fst)) h3.to₂
  exact (Primrec.list_flatMap (Data.primrec_bitStrsOfLen.comp Primrec.fst) h2.to₂).to₂

def accListW (s T : ℕ) (fA fB : BitStr → ℕ)
    (acc? : BitStr → BitStr → BitStr → BitStr → Bool) : List (ℕ × ℕ × ℕ × ℕ) :=
  (Data.bitStrsOfLen s).flatMap fun x =>
    (Data.bitStrsOfLen s).flatMap fun y =>
      (Data.bitStrsLE T).flatMap fun a =>
        (Data.bitStrsLE T).filterMap fun b =>
          if acc? x y a b then
            some (fA x, fB y, (Data.bitStrsLE T).idxOf a, (Data.bitStrsLE T).idxOf b)
          else none

theorem mem_accListW_iff {s T : ℕ} {fA fB : BitStr → ℕ}
    {acc? : BitStr → BitStr → BitStr → BitStr → Bool} {i j k l : ℕ} :
    (i, j, k, l) ∈ accListW s T fA fB acc? ↔
      ∃ x ∈ Data.bitStrsOfLen s, ∃ y ∈ Data.bitStrsOfLen s,
        ∃ a ∈ Data.bitStrsLE T, ∃ b ∈ Data.bitStrsLE T,
          acc? x y a b = true ∧ i = fA x ∧ j = fB y ∧
            k = (Data.bitStrsLE T).idxOf a ∧ l = (Data.bitStrsLE T).idxOf b := by
  simp only [accListW, List.mem_flatMap, List.mem_filterMap]
  constructor
  · rintro ⟨x, hx, y, hy, a, ha, b, hb, h⟩
    by_cases hc : acc? x y a b
    · rw [if_pos hc] at h
      obtain ⟨hi, hj, hk, hl⟩ : fA x = i ∧ fB y = j ∧
          (Data.bitStrsLE T).idxOf a = k ∧ (Data.bitStrsLE T).idxOf b = l := by simpa using h
      exact ⟨x, hx, y, hy, a, ha, b, hb, hc, hi.symm, hj.symm, hk.symm, hl.symm⟩
    · rw [if_neg hc] at h; exact absurd h (by simp)
  · rintro ⟨x, hx, y, hy, a, ha, b, hb, hc, rfl, rfl, rfl, rfl⟩
    exact ⟨x, hx, y, hy, a, ha, b, hb, by rw [if_pos hc]⟩

theorem accListW_eq_filterMap (s T : ℕ) (fA fB : BitStr → ℕ)
    (acc? : BitStr → BitStr → BitStr → BitStr → Bool) :
    accListW s T fA fB acc? = (tuples s T).filterMap fun q =>
      if acc? q.1 q.2.1 q.2.2.1 q.2.2.2 then
        some (fA q.1, fB q.2.1,
          (Data.bitStrsLE T).idxOf q.2.2.1, (Data.bitStrsLE T).idxOf q.2.2.2)
      else none := by
  simp only [accListW, tuples, List.filterMap_flatMap, List.filterMap_map, Function.comp_def]

theorem primrec_accListW {α : Type*} [Primcodable α] {s T : α → ℕ} {fA fB : BitStr → ℕ}
    {acc? : α → BitStr → BitStr → BitStr → BitStr → Bool}
    (hs : Primrec s) (hT : Primrec T) (hfA : Primrec fA) (hfB : Primrec fB)
    (hacc : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr =>
      acc? q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) :
    Primrec fun a => Verifier.accListW (s a) (T a) fA fB (acc? a) := by
  have hbl : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr =>
      Data.bitStrsLE (T q.1) := Data.primrec_bitStrsLE.comp (hT.comp Primrec.fst)
  have hbody : Primrec₂ fun (a : α) (q : BitStr × BitStr × BitStr × BitStr) =>
      (if acc? a q.1 q.2.1 q.2.2.1 q.2.2.2 then
        some (fA q.1, fB q.2.1,
          (Data.bitStrsLE (T a)).idxOf q.2.2.1, (Data.bitStrsLE (T a)).idxOf q.2.2.2)
        else none) := by
    refine Primrec.ite ⟨inferInstance, hacc.of_eq fun q => by
        cases h : acc? q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 <;> simp [h]⟩ ?_ (Primrec.const none)
    refine Primrec.option_some.comp
      ((hfA.comp (Primrec.fst.comp Primrec.snd)).pair
        ((hfB.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))).pair
          ((Cost.primrec_idxOf_bitStr.comp
              (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hbl).pair
            (Cost.primrec_idxOf_bitStr.comp
              (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))) hbl))))
  exact (Primrec.listFilterMap (primrec_tuples.comp hs hT) hbody).of_eq fun a =>
    (accListW_eq_filterMap (s a) (T a) fA fB (acc? a)).symm

/-- Prepending a fixed tag bit is primitive recursive. -/
theorem primrec_tagIdxOf (b : Bool) : Primrec fun z : BitStr => bitsToIdx (b :: z) :=
  primrec_bitsToIdx.comp (Primrec.list_cons.comp (Primrec.const b) Primrec.id)

end Verifier

/-! ## The tabulation on parameters alone

`tabOf sd pd s T B k n` is the `GameData` seven parameters describe: `sd` the encoded sampler
program, `pd` the encoded decider program, `s` the sampler's dimension at level `n`, `T` the
answer-length cut, `B` and `k` the coefficient and the degree of the budget the two sampler
runs get, and `n` the level itself. Nothing here mentions a `Verifier`, and that is
the point — a `Verifier` is a structure carrying proofs, so a function of one is not data,
while `Primrec` needs its input to be. The bridge back, that these parameters compute the
verifier's own sampler and decider, is `MIPRE.Halting.dimOf_eq`, `margOf_eq` and `accOf_iff`
in `Halting/Instantiation.lean` — the first two at every string and every level, the third on
an `n`-bounded verifier.

The three components each run one program under a budget, and the budgets differ: `dimOf` and
`margOf` one sampler query each (`CL.Sampler.queryUnder` at the `B * (|q| + 1) ^ k` passed in,
which the caller takes from the sampler's own time bound), `accOf` one decider run
(`Decider.acceptBudget` at `T = n ^ n`, `k = n`, the budget `n`-boundedness supplies — see
`accOf`, which cannot be re-budgeted and says why). Each defaults — to `0`, `[]`, `false` — when
the budget is missed or the answer does not decode, which is what makes them total; where the
budget is the right one the default is never taken.

The questions are *doubled*: Alice's index is her marginal's bit string with a `false` tag
prepended, Bob's with a `true` tag, so `nX + 1 = 2 ^ (s + 1)` and the acceptance table is
`Verifier.accListW` at those two indexings rather than `accList`. The packing is the section
"The doubled question alphabet, indexed" above; why the doubling is needed at all is in
`Foundations/GameDouble.lean`.
-/

namespace Halting

def dimOf (sd : Data) (B k n : ℕ) : ℕ :=
  ((Machine.runForD sd (encode (n, CL.Sampler.Query.dimension))
      (B * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ k)).bind
    fun d => (SizedEncoding.decode d : Option ℕ)).getD 0

/-- Player `w`'s marginal question at the point `z`, under the budget `B * (|q| + 1) ^ k`. -/
def margOf (sd : Data) (B k n : ℕ) (w : Player) (z : BitStr) : BitStr :=
  ((Machine.runForD sd (encode (n, CL.Sampler.Query.marginal w 7 z))
      (B * ((encode (CL.Sampler.Query.marginal w 7 z) : Data).size + 1) ^ k)).bind
    fun d => (SizedEncoding.decode d : Option BitStr)).getD []

/-- Acceptance, from the encoded decider program alone. Unlike the two sampler runs this one
cannot be re-budgeted off `GapCompression.sampler_time`: the decider of the verifier a string
denotes is the string's *own*, wrapped, and nothing bounds it unconditionally. So `accOf` keeps
the budget `n`-boundedness supplies, and `MIPRE.Halting.accOf_iff` keeps its hypothesis.

`decide (… = some …)` rather than `… == some …`: the `BEq` a `==` elaborates to here is not the
one `Primrec.eq` is stated at, and reconciling them is a long detour for no gain. -/
def accOf (pd : Data) (n : ℕ) (x y a b : BitStr) : Bool :=
  decide (Machine.runForD pd (encode (n, x, y, a, b))
    (Decider.acceptBudget (n ^ n) n x y a b) = some (encode true))

/-- **The tabulation**, doubled and re-budgeted.  Alice's question index is her marginal's bit
string with a `false` tag prepended, Bob's with a `true` tag: the two blocks are disjoint and
the diagonal carries no weight.  The weight list still enumerates `𝔽₂^s` once, so the total
weight is still `2 ^ s`. -/
def tabOf (sd pd : Data) (s T B k n : ℕ) : GameData where
  nX := 2 ^ (s + 1) - 1
  nA := (Data.bitStrsLE T).length - 1
  w := Verifier.weightList s
        (fun z => Verifier.bitsToIdx (false :: margOf sd B k n .alice z))
        (fun z => Verifier.bitsToIdx (true :: margOf sd B k n .bob z))
  acc := Verifier.accListW s T (fun u => Verifier.bitsToIdx (false :: u))
          (fun v => Verifier.bitsToIdx (true :: v)) (accOf pd n)

-- The `Primrec` composition below exceeds the default heartbeat budget under Mathlib
-- v4.35 (the unifier unfolds the encodings); it elaborates in seconds with a larger one.
set_option maxHeartbeats 1000000 in
theorem primrec_dimOf {α : Type*} [Primcodable α] {sd : α → Data} {B lvl : α → ℕ} (k : ℕ)
    (hsd : Primrec sd) (hB : Primrec B) (hlvl : Primrec lvl) :
    Primrec fun a : α => dimOf (sd a) (B a) k (lvl a) := by
  have hbudget : Primrec fun a : α =>
      B a * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ k :=
    Primrec.nat_mul.comp hB (primrec_nat_pow.comp (Primrec.const _) (Primrec.const k))
  have hinput : Primrec fun a : α => (encode (lvl a, CL.Sampler.Query.dimension) : Data) :=
    Data.primrec_cons.comp (Data.primrec_encode_nat.comp hlvl)
      (Primrec.const (encode CL.Sampler.Query.dimension : Data))
  exact Primrec.option_getD.comp
    (Primrec.option_bind (Machine.primrec_runForD.comp ((hsd.pair hinput).pair hbudget))
      (Data.primrec_decode_nat.comp Primrec.snd).to₂)
    (Primrec.const 0)

-- The `Primrec` composition below exceeds the default heartbeat budget under Mathlib
-- v4.35 (the unifier unfolds the encodings); it elaborates in seconds with a larger one.
set_option maxHeartbeats 1000000 in
theorem primrec_margOf {α : Type*} [Primcodable α] {sd : α → Data} {B lvl : α → ℕ} (k : ℕ)
    (hsd : Primrec sd) (hB : Primrec B) (hlvl : Primrec lvl) (w : Player) :
    Primrec fun q : α × BitStr => margOf (sd q.1) (B q.1) k (lvl q.1) w q.2 := by
  have hq : Primrec fun q : α × BitStr =>
      (encode (CL.Sampler.Query.marginal w 7 q.2) : Data) :=
    (CL.Sampler.primrec_encode_marginal w 7).comp Primrec.snd
  have hinput : Primrec fun q : α × BitStr =>
      (encode (lvl q.1, CL.Sampler.Query.marginal w 7 q.2) : Data) :=
    Data.primrec_cons.comp (Data.primrec_encode_nat.comp (hlvl.comp Primrec.fst)) hq
  have hbudget : Primrec fun q : α × BitStr =>
      B q.1 * ((encode (CL.Sampler.Query.marginal w 7 q.2) : Data).size + 1) ^ k :=
    Primrec.nat_mul.comp (hB.comp Primrec.fst)
      (primrec_nat_pow.comp (Primrec.succ.comp (Data.primrec_size.comp hq)) (Primrec.const k))
  exact Primrec.option_getD.comp
    (Primrec.option_bind
      (Machine.primrec_runForD.comp (((hsd.comp Primrec.fst).pair hinput).pair hbudget))
      (Data.primrec_decode_bitStr.comp Primrec.snd).to₂)
    (Primrec.const [])

/-- The weight list of the doubled, re-budgeted tabulation.  `Verifier.weightList` itself is
untouched: only the two index maps it is applied to have changed. -/
theorem primrec_weightList {α : Type*} [Primcodable α] {sd : α → Data} {s B lvl : α → ℕ}
    (k : ℕ) (hsd : Primrec sd) (hs : Primrec s) (hB : Primrec B) (hlvl : Primrec lvl) :
    Primrec fun a : α =>
      Verifier.weightList (s a)
        (fun z => Verifier.bitsToIdx (false :: margOf (sd a) (B a) k (lvl a) .alice z))
        (fun z => Verifier.bitsToIdx (true :: margOf (sd a) (B a) k (lvl a) .bob z)) := by
  refine Primrec.list_map (Data.primrec_bitStrsOfLen.comp hs) ?_
  exact (((Verifier.primrec_tagIdxOf false).comp
      (primrec_margOf k hsd hB hlvl Player.alice)).pair
    (((Verifier.primrec_tagIdxOf true).comp
      (primrec_margOf k hsd hB hlvl Player.bob)).pair (Primrec.const 1))).to₂

set_option maxHeartbeats 1000000 in
/-- `primrec_accOf`, generic in the ambient parameter type.  `accOf` reads only the decider
data and the level, so the shape of the tuple carrying them is irrelevant.  Stating it this way
is what makes the re-budget cheap: a change to `tabOf`'s parameter list never re-runs this
proof, which measures 210049 heartbeats at one fixed tuple, and composing it with a projection
to reach a wider one times out at the default budget. -/
theorem primrec_accOf {α : Type*} [Primcodable α] {pd : α → Data} {lvl : α → ℕ}
    (hpd : Primrec pd) (hlvl : Primrec lvl) :
    Primrec fun q : α × BitStr × BitStr × BitStr × BitStr =>
      accOf (pd q.1) (lvl q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := by
  have hpd' : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr => pd q.1 :=
    hpd.comp Primrec.fst
  have hn : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr => lvl q.1 :=
    hlvl.comp Primrec.fst
  have hx : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr => q.2.1 :=
    Primrec.fst.comp Primrec.snd
  have hy : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr => q.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have ha : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr => q.2.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hb : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr => q.2.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hebs : Primrec fun l : BitStr => (encode l : Data) := primrec_encode_bitStr
  have htup : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr => (encode q.2 : Data) :=
    Data.primrec_cons.comp (hebs.comp hx)
      (Data.primrec_cons.comp (hebs.comp hy)
        (Data.primrec_cons.comp (hebs.comp ha) (hebs.comp hb)))
  have hinput : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr =>
      (encode (lvl q.1, q.2) : Data) :=
    Data.primrec_cons.comp (Data.primrec_encode_nat.comp hn) htup
  have hbudget : Primrec fun q : α × BitStr × BitStr × BitStr × BitStr =>
      Decider.acceptBudget (lvl q.1 ^ lvl q.1) (lvl q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 :=
    Primrec.nat_mul.comp (primrec_nat_pow.comp hn hn)
      (primrec_nat_pow.comp (Primrec.succ.comp (Data.primrec_size.comp htup)) hn)
  have hfin : PrimrecPred fun q : α × BitStr × BitStr × BitStr × BitStr =>
      Machine.runForD (pd q.1) (encode (lvl q.1, q.2))
        (Decider.acceptBudget (lvl q.1 ^ lvl q.1) (lvl q.1) q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
        = some (encode true) :=
    Primrec.eq.comp (Machine.primrec_runForD.comp ((hpd'.pair hinput).pair hbudget))
      (Primrec.const (some (encode true) : Option Data))
  exact (Primrec.ite hfin (Primrec.const true) (Primrec.const false)).of_eq fun q => by
    simp only [accOf]; split <;> simp_all

/-- **O2, computability, on numbers alone**: the doubled, re-budgeted tabulation is primitive
recursive in every one of its parameters. -/
theorem primrec_tabOf {α : Type*} [Primcodable α] {sd pd : α → Data} {s T B lvl : α → ℕ}
    (k : ℕ) (hsd : Primrec sd) (hpd : Primrec pd) (hs : Primrec s) (hT : Primrec T)
    (hB : Primrec B) (hlvl : Primrec lvl) :
    Primrec fun a : α => tabOf (sd a) (pd a) (s a) (T a) (B a) k (lvl a) := by
  have hnX : Primrec fun a : α => 2 ^ (s a + 1) - 1 :=
    Primrec.nat_sub.comp
      (primrec_nat_pow.comp (Primrec.const 2) (Primrec.succ.comp hs)) (Primrec.const 1)
  have hnA : Primrec fun a : α => (Data.bitStrsLE (T a)).length - 1 :=
    Primrec.nat_sub.comp (Primrec.list_length.comp (Data.primrec_bitStrsLE.comp hT))
      (Primrec.const 1)
  have hacc := Verifier.primrec_accListW (s := s) (T := T)
    (fA := fun u => Verifier.bitsToIdx (false :: u))
    (fB := fun v => Verifier.bitsToIdx (true :: v))
    (acc? := fun a => accOf (pd a) (lvl a)) hs hT
    (Verifier.primrec_tagIdxOf false) (Verifier.primrec_tagIdxOf true)
    (primrec_accOf hpd hlvl)
  refine ((Primrec.of_equiv_symm (e := GameData.equivTuple)).comp
    (hnX.pair (hnA.pair ((primrec_weightList k hsd hs hB hlvl).pair hacc)))).of_eq ?_
  intro a
  rfl

end Halting

end MIPRE

end

/- MIPRE.Foundations.SyncTransport -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# A verifier's game and its tabulation, in the synchronous value

`MIPRE.Verifier.quantumValue_toGame_eq_valStar` (`Foundations/Halting/Enumerate.lean`) carries
`val*` from `𝒱_n` to a game description tabulating it. This file is its synchronous counterpart,
which is what blueprint `thm:halting` item 1 needs: the witness there is a value-`1` *PCC*
strategy, so the conclusion is about the synchronous value, and the headline
`HaltingGameValue.halting_reduces_to_gameValue` is stated in `HaltingGameValue.gameValue`.

A game description denotes a *synchronous* game by construction, so it can match `V.game n T`
itself only where `𝒱_n` is synchronous (`MIPRE.Verifier.isSynchronousAt_of_game_matches`) —
and the class `B` of the halting reduction does not ask for synchronicity. So every bridge here
matches `g` against `V.doubledGame n T` (`Foundations/GapCompression.lean`, over
`Foundations/GameDouble.lean`), the game on `Bool × 𝒳` whose distribution avoids the diagonal
outright; `V.HasPerfectPCC n T` is a strategy of that game to begin with. Given a description
`g` whose distribution and decision predicate match those of the doubled game along
equivalences `eX`, `eA` of the alphabets:

* `Verifier.quantumValue_toGame_eq_valStar_doubled`: `quantumValue g.game = val*(𝒱_n)`, with no
  synchronicity hypothesis;
* `Verifier.exists_perfectPCC_syncGame_doubled`: `V.HasPerfectPCC n T` (blueprint `def:pcc`,
  the completeness hypothesis of `thm:compression`) gives a value-`1` PCC synchronous strategy
  for `g.syncGame`, by `MIPRE.SyncStrategy.relabel`;
* `Verifier.syncValue_syncGame_eq_one_doubled` and `Verifier.gameValue_toGame_eq_one_doubled`:
  hence `MIPRE.syncValue g.syncGame = 1`, hence `HaltingGameValue.gameValue g.toGame = 1`,
  through `HaltingGameValue.GameData.gameValue_eq_syncValue`;
* `Verifier.gameValue_toGame_le_of_valStar_le_doubled`: in the other direction `val*(𝒱_n) ≤ c`
  gives `gameValue g.toGame ≤ c`, since `synval ≤ val*` (blueprint `lem:sync-le-valstar`). This
  is the soundness half, and it needs no PCC strategy; `gameValue_toGame_le_of_valStar_le` is
  the same statement against `V.game n T` itself, kept because it holds and costs nothing.

These are the bridges that separate `MIPRE.Halting.halting_reduction`, which concludes in
`val*`, from `thm:halting` as the blueprint states it; `MIPRE.Halting.tab_value` and
`gameValue_tab_eq_one` are proved from them. Three un-doubled bridges that carried a PCC
strategy onto a description matching `𝒱_n` itself were removed when `HasPerfectPCC` moved to
the doubled game (issue #77): a strategy of the doubled game has no reason to agree with itself
across the two tags, so it does not restrict to a synchronous strategy of `𝒱_n`, and nothing
fed them.
-/

namespace MIPRE

namespace Verifier

open HaltingGameValue (GameData)

variable {ℓ : ℕ} (V : Verifier ℓ) (n T : ℕ) (g : GameData)

/-- **The soundness bridge.** An upper bound on `val*(𝒱_n)` is an upper bound on the value of a
tabulation of it, in the value of `HaltingGameValue`: the quantum value transports along the
relabelings (`quantumValue_eq_of_equiv`) and dominates the synchronous value (blueprint
`lem:sync-le-valstar`). No PCC strategy is involved. -/
theorem gameValue_toGame_le_of_valStar_le {c : ℝ}
    (eX : Fin (g.nX + 1) ≃ V.Questions n) (eA : Fin (g.nA + 1) ≃ Answers T)
    (hμ : ∀ i j, g.game.μ i j = V.sampler.dist n (eX i) (eX j))
    (hD : ∀ i j k l, g.game.D i j k l = (V.game n T).D (eX i) (eX j) (eA k) (eA l))
    (hV : V.valStar n T ≤ c) :
    HaltingGameValue.gameValue g.toGame ≤ c := by
  rw [g.gameValue_eq_syncValue]
  refine (syncValue_le_quantumValue g.syncGame).trans ?_
  rwa [show g.syncGame.toGame = g.game from rfl,
    quantumValue_eq_of_equiv (V.game n T) g.game eX eX eA eA hμ hD]

/-! ## The bridges against the doubled game -/

/-- **The value bridge, doubled, in any model.** A game description matching `𝒱_n`'s doubled
game along relabelings of the two alphabets has the value of `𝒱_n` in every value model
(`ValueModel`): the value transports along the relabelings (`ValueModel.eq_of_equiv`) and the
doubling keeps it (`Verifier.val_doubledGame`). -/
theorem val_toGame_eq_doubled (ω : ValueModel)
    (eX : Fin (g.nX + 1) ≃ Bool × V.Questions n) (eA : Fin (g.nA + 1) ≃ Answers T)
    (hμ : ∀ i j, g.game.μ i j = (V.doubledGame n T).μ (eX i) (eX j))
    (hD : ∀ i j k l, g.game.D i j k l = (V.doubledGame n T).D (eX i) (eX j) (eA k) (eA l)) :
    ω.val g.game = V.val ω n T := by
  rw [← V.val_doubledGame ω n T]
  exact ω.eq_of_equiv (V.doubledGame n T).toGame g.game eX eX eA eA hμ hD

/-- **The value bridge, doubled.** A game description matching `𝒱_n`'s *doubled* game along
relabelings of the two alphabets has the value of `𝒱_n` — the doubled replacement of
`quantumValue_toGame_eq_valStar`, and unlike it free of any synchronicity hypothesis. Note
that `hD` here is total, on every question pair including the diagonal: the doubled game
rejects off the tag block, exactly as a `GameData` does, so `quantumValue_eq_of_equiv` applies
unchanged and no support-restricted version of it is needed. -/
theorem quantumValue_toGame_eq_valStar_doubled
    (eX : Fin (g.nX + 1) ≃ Bool × V.Questions n) (eA : Fin (g.nA + 1) ≃ Answers T)
    (hμ : ∀ i j, g.game.μ i j = (V.doubledGame n T).μ (eX i) (eX j))
    (hD : ∀ i j k l, g.game.D i j k l = (V.doubledGame n T).D (eX i) (eX j) (eA k) (eA l)) :
    quantumValue g.game = V.valStar n T :=
  V.val_toGame_eq_doubled n T g .tensor eX eA hμ hD

/-- **The completeness bridge, doubled.** `HasPerfectPCC` is a strategy of the doubled game
already, so it is relabeled along the equivalences by `SyncStrategy.relabel` and nothing
else. -/
theorem exists_perfectPCC_syncGame_doubled
    (eX : Fin (g.nX + 1) ≃ Bool × V.Questions n) (eA : Fin (g.nA + 1) ≃ Answers T)
    (hμ : ∀ i j, g.game.μ i j = (V.doubledGame n T).μ (eX i) (eX j))
    (hD : ∀ i j k l, g.game.D i j k l = (V.doubledGame n T).D (eX i) (eX j) (eA k) (eA l))
    (hV : V.HasPerfectPCC n T) :
    ∃ S : SyncStrategy g.syncGame, S.IsPCC ∧ S.value = 1 := by
  obtain ⟨S, hPCC, hval⟩ := hV
  refine ⟨S.relabel g.syncGame eX eA, S.isPCC_relabel hPCC g.syncGame eX eA hμ, ?_⟩
  rw [S.value_relabel g.syncGame eX eA hμ hD, hval]

/-- **The completeness bridge, doubled, in the synchronous value.** -/
theorem syncValue_syncGame_eq_one_doubled
    (eX : Fin (g.nX + 1) ≃ Bool × V.Questions n) (eA : Fin (g.nA + 1) ≃ Answers T)
    (hμ : ∀ i j, g.game.μ i j = (V.doubledGame n T).μ (eX i) (eX j))
    (hD : ∀ i j k l, g.game.D i j k l = (V.doubledGame n T).D (eX i) (eX j) (eA k) (eA l))
    (hV : V.HasPerfectPCC n T) :
    syncValue g.syncGame = 1 := by
  obtain ⟨S, -, hval⟩ := V.exists_perfectPCC_syncGame_doubled n T g eX eA hμ hD hV
  refine le_antisymm (syncValue_le_one _) ?_
  rw [← hval]
  exact le_ciSup (SyncStrategy.bddAbove_range_value _) S

/-- **The completeness bridge, doubled, in the value of `HaltingGameValue`.** This is what
`MIPRE.Halting.gameValue_tab_eq_one` is proved from, and so what item 1 of blueprint
`thm:halting` rests on. -/
theorem gameValue_toGame_eq_one_doubled
    (eX : Fin (g.nX + 1) ≃ Bool × V.Questions n) (eA : Fin (g.nA + 1) ≃ Answers T)
    (hμ : ∀ i j, g.game.μ i j = (V.doubledGame n T).μ (eX i) (eX j))
    (hD : ∀ i j k l, g.game.D i j k l = (V.doubledGame n T).D (eX i) (eX j) (eA k) (eA l))
    (hV : V.HasPerfectPCC n T) :
    HaltingGameValue.gameValue g.toGame = 1 := by
  rw [g.gameValue_eq_syncValue]
  exact V.syncValue_syncGame_eq_one_doubled n T g eX eA hμ hD hV

/-- **The soundness bridge, doubled.** Its hypothesis is an upper bound on `val*` and nothing
is assumed of the decider. -/
theorem gameValue_toGame_le_of_valStar_le_doubled {c : ℝ}
    (eX : Fin (g.nX + 1) ≃ Bool × V.Questions n) (eA : Fin (g.nA + 1) ≃ Answers T)
    (hμ : ∀ i j, g.game.μ i j = (V.doubledGame n T).μ (eX i) (eX j))
    (hD : ∀ i j k l, g.game.D i j k l = (V.doubledGame n T).D (eX i) (eX j) (eA k) (eA l))
    (hV : V.valStar n T ≤ c) :
    HaltingGameValue.gameValue g.toGame ≤ c := by
  rw [g.gameValue_eq_syncValue]
  refine (syncValue_le_quantumValue g.syncGame).trans ?_
  rw [show g.syncGame.toGame = g.game from rfl,
    V.quantumValue_toGame_eq_valStar_doubled n T g eX eA hμ hD]
  exact hV

end Verifier

end MIPRE

end


