-- Prove2me | Definitions.hex_23.hex_6a.Def_NCTBatch236
-- name    : NCTBatch236
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:57:20.725559+00:00
-- url     : https://prove2.me/theorems/236ae3f6-e114-5683-a455-c7b100d7d277
-- title:
--   Perfect completeness of the answer reduction
-- statement:
--   The honest proof data satisfy the checks of the answer-reduced verifier. Its parameter program and the circuit formulas compute the finite test realizing these checks.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/AnswerReduction/ArLpSlots.lean
--   Companion modules in the same revision include MIPRE.Background.AnswerReduction.Complete, MIPRE.Background.Tailored.AnswerReduction.ArParCore, MIPRE.Background.Tailored.AnswerReduction.ArCirc, MIPRE.Background.Tailored.AnswerReduction.ArLpField, MIPRE.Background.Tailored.AnswerReduction.ArLpLd.

import Definitions.hex_27.hex_06.Def_NCTBatch230
import Definitions.hex_08.hex_fd.Def_NCTBatch193
import Definitions.hex_fc.hex_03.Def_NCTBatch127
import Definitions.hex_d3.hex_b6.Def_NCTBatch223
import Definitions.hex_7c.hex_bf.Def_NCTBatch190
import Definitions.hex_58.hex_9c.Def_NCTBatch151
import Definitions.hex_46.hex_c5.Def_NCTBatch233
import Definitions.hex_b4.hex_cd.Def_NCTBatch137
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_48.hex_27.Def_NCTBatch212
import Definitions.hex_e2.hex_67.Def_NCTBatch167

/- MIPRE.Background.AnswerReduction.Complete -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Completeness of answer reduction

Piece AR-4 of `planning/answer-reduction.md`, concluded (`lem:ar-completeness`, with
`lem:oracle-timeout-pcc` in the ambient form the contract uses): for `λ, μ ≥ 1`, an input within
its budget whose decider has size at most `σ` and which has a value-`1` PCC strategy at the answer
bound `2^{(λn + 1)^μ}` gives an answer-reduced verifier with a value-`1` PCC strategy at the answer
cut (`arVerifier_hasPerfectPCC`), hence at the output bound (`arVerifier_completeness`).

The typed game's completeness (`exists_typedGame_perfectPCC`) asks for good PCP proofs of the
pairs the input decider accepts. They are the PCP decider's (`SAT.PcpDecider.completeness`), under
three facts:

* **the decider accepts within the PCP's time bound** `T = 2^{(Q + 5)(μ + 1)}`
  (`acceptsWithin_of_accepts`): an input within its budget runs within `2^Q (|d| + 1)^μ` on every
  input, and on answers of length at most `2^Q` that is at most `T` — the timeout the paper's
  `lem:oracle-timeout-pcc` handles by truncation is here a consequence of determinism, since the
  answer alphabet is already cut at `2^Q`;
* **the PCP's input is valid** (`valid_of`): `Q ≤ T`, `2 log n ≤ T`, `|𝒟| ≤ σ` and questions of
  length at most `Q`. The second is where `λ, μ ≥ 1` is needed (`Q ≥ n + 1`);
* **the PCP's field is the Shoup field** the answer-reduced sampler downsizes along
  (`ShoupField`, a hypothesis on the PCP decider like `ParamsBound`): the game check hands the PCP
  verifier the view in the Shoup representation, and the PCP's completeness is stated in its own.

Then the detyping compiler's completeness (`CL.Detyping.DeciderProgram.verifier_hasPerfectPCC`)
carries the typed strategy to the output verifier, its typed predicate being the typed game's at
the answer cut (`typedDecider`'s `accepts_iff`).
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.LIDT MIPRE.LowDegree SAT Pcp Cost

/-- **The PCP's field is the Shoup field**, for every admissible extension degree. -/
def ShoupField (PD : PcpDecider) : Prop :=
  ∀ k (h : Odd k), PD.fld k h = shoupAdmissibleField k h

/-! ## The view of a good proof -/

theorem vecBits_ofProof {P : PcpParams} (hk : 1 ≤ P.k) (pf : PcpProof P (Fq P hk))
    (z : Fin P.m' → Fq P hk) :
    (fld P hk).vecBits (fun j => MvPolynomial.eval z ((ofProof hk pf).c j)) =
      (fld P hk).vecBits (pf.ev z).1 ++ (fld P hk).vecBits (pf.ev z).2 := by
  simp only [BinField.vecBits, ← List.map_append]
  congr 1
  rw [List.ofFn_congr (show P.m' + 6 = 5 + (P.m' + 1) by omega), List.ofFn_add]
  congr 1
  · congr 1
    funext i
    simp only [ofProof, PcpProof.ev]
    rw [dif_pos (by simp), MvPolynomial.eval_rename]
    rfl
  · congr 1
    funext j
    simp only [ofProof, PcpProof.ev]
    rw [dif_neg (by simp)]
    congr 2
    ext
    simp

/-! ## The PCP's hypotheses -/

section Hyps

variable {ℓ : ℕ} (V : Verifier (ℓ + 1)) (lam mu sigma n : ℕ)

theorem pow_le_tPcp : 2 ^ arQ lam mu n * (2 ^ (arQ lam mu n + 5)) ^ mu ≤ tPcp lam mu n := by
  rw [← pow_mul, ← pow_add, tPcp]
  exact Nat.pow_le_pow_right (by norm_num) (by nlinarith)

/-- **The input decider accepts within the PCP's time bound**: an accepted input of questions at
most `Q` long and answers at most `2^Q` long is accepted within `T = 2^{(Q + 5)(μ + 1)}`, by
determinism, when the decider is within its budget. -/
theorem acceptsWithin_of_accepts (hV : V.Within n (inBudget lam mu n)) {x y a b : BitStr}
    (hx : x.length ≤ arQ lam mu n) (hy : y.length ≤ arQ lam mu n)
    (ha : a.length ≤ inAns lam mu n) (hb : b.length ≤ inAns lam mu n)
    (h : V.decider.Accepts n x y a b) : V.decider.AcceptsWithin n x y a b (tPcp lam mu n) := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨r, t', hle, hrun⟩ := hV.decider_time (encode (x, y, a, b))
  obtain ⟨-, rfl⟩ := Eval.deterministic ht hrun
  refine ⟨t, hle.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _)).trans
    (pow_le_tPcp lam mu n)), ht⟩
  have ex := esize_bitStr_le x
  have ey := esize_bitStr_le y
  have ea := esize_bitStr_le a
  have eb := esize_bitStr_le b
  have hQ : arQ lam mu n < 2 ^ arQ lam mu n := Nat.lt_two_pow_self
  have hsz : (encode (x, y, a, b) : Data).size =
      esize x + (esize y + (esize a + esize b + 1) + 1) + 1 := rfl
  change a.length ≤ 2 ^ arQ lam mu n at ha
  change b.length ≤ 2 ^ arQ lam mu n at hb
  rw [hsz, pow_add, show (2 : ℕ) ^ 5 = 32 by norm_num]
  omega

/-- **The PCP's input is valid**, for `λ, μ ≥ 1`. -/
theorem valid_of (hlam : 1 ≤ lam) (hmu : 1 ≤ mu) (hV : V.Within n (inBudget lam mu n))
    (hsz : V.decider.size ≤ sigma) (x : Fin (V.sampler.dim n) → 𝔽₂) :
    Valid V.decider.prog n (tPcp lam mu n) (arQ lam mu n) sigma
      (toBits ((V.sampler.cl n .alice).eval x)) (toBits ((V.sampler.cl n .bob).eval x)) := by
  have hQT : 2 * arQ lam mu n ≤ tPcp lam mu n := by
    have h1 : 2 * arQ lam mu n ≤ 2 ^ (arQ lam mu n + 1) := by
      rw [pow_succ]
      have := (Nat.lt_two_pow_self (n := arQ lam mu n)).le
      omega
    exact h1.trans (Nat.pow_le_pow_right (by norm_num)
      (by have := Nat.le_mul_of_pos_right (arQ lam mu n + 5) (show 0 < mu + 1 by omega); omega))
  have hdim : V.sampler.dim n ≤ arQ lam mu n := hV.sampler_dim
  have hn : n ≤ arQ lam mu n := by
    have h1 : n ≤ lam * n + 1 := by nlinarith
    exact h1.trans (Nat.le_self_pow (by omega) _)
  refine ⟨by omega, ?_, hsz, by simp [length_toBits]; omega, by simp [length_toBits]; omega⟩
  have : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

end Hyps

/-! ## The answer-reduced verifier -/

section Final

variable (PD : PcpDecider) (lam mu sigma : ℕ) {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ)

local notation "F" => family PD lam mu sigma

/-- **Good PCP proofs exist** for the pairs the input decider accepts, by the PCP's completeness. -/
theorem exists_proofGood (hF : ShoupField PD) (hlam : 1 ≤ lam) (hmu : 1 ≤ mu)
    (hV : V.Within n (inBudget lam mu n)) (hsz : V.decider.size ≤ sigma)
    (x : Fin (V.sampler.dim n) → 𝔽₂) (a b : Verifier.Answers (inAns lam mu n))
    (h : (V.seeded n (inAns lam mu n)).D ((V.sampler.cl n .alice).eval x)
      ((V.sampler.cl n .bob).eval x) a b = true) :
    ∃ pf, ProofGood ((F).hk n) (chk PD V lam mu sigma n) x a.1 b.1 pf := by
  have hacc : V.decider.Accepts n (toBits ((V.sampler.cl n .alice).eval x))
      (toBits ((V.sampler.cl n .bob).eval x)) a.1 b.1 := by
    simpa [SeededGame.ofCL, Verifier.game] using h
  have hdim : V.sampler.dim n ≤ arQ lam mu n := hV.sampler_dim
  have hAT : inAns lam mu n ≤ tPcp lam mu n := show 2 ^ arQ lam mu n ≤ _ from
    Nat.pow_le_pow_right (by norm_num)
    (by have := Nat.le_mul_of_pos_right (arQ lam mu n + 5) (show 0 < mu + 1 by omega); omega)
  have hAW := acceptsWithin_of_accepts V lam mu n hV (by simp [length_toBits, hdim])
    (by simp [length_toBits, hdim]) a.2 b.2 hacc
  obtain ⟨pf, h0, h1, hv⟩ := PD.completeness V.decider n (tPcp lam mu n) (arQ lam mu n) sigma _ _
    (valid_of V lam mu sigma n hlam hmu hV hsz x) a.1 b.1 (a.2.trans hAT) (b.2.trans hAT) hAW
  have key : ∀ E : BinField ((F).par n).k, E = fld ((F).par n) ((F).hk n) →
      ∀ pf : PcpProof ((F).par n) E.carrier,
        pf.g 0 = ldEnc (answerVec E.carrier ((F).par n).m a.1) →
        pf.g 1 = ldEnc (answerVec E.carrier ((F).par n).m b.1) →
        (∀ z, PD.verify (pcpInput V.decider.prog n (tPcp lam mu n) (arQ lam mu n) sigma
          (toBits ((V.sampler.cl n .alice).eval x)) (toBits ((V.sampler.cl n .bob).eval x))
          (pf.rawView E z).1 (pf.rawView E z).2) = true) →
        ∃ pf, ProofGood ((F).hk n) (chk PD V lam mu sigma n) x a.1 b.1 pf := by
    rintro E rfl pf h0 h1 hv
    refine ⟨pf, h0, h1, fun z => ?_⟩
    simp only [chk, gameCheck]
    rw [vecBits_ofProof]
    exact hv z
  exact key _ (by rw [hF]; rfl) pf h0 h1 hv

/-- The zero PCP proof. -/
def zeroProof (P : PcpParams) (hk : 1 ≤ P.k) : PcpProof P (Fq P hk) :=
  ⟨0, 0, fun _ _ => by simp, fun _ _ => by simp⟩

open Classical in
/-- **The oracles' PCP proofs**: a good proof where there is one. -/
def arPf (x : Fin (V.sampler.dim n) → 𝔽₂) (a b : BitStr) :
    PcpProof ((F).par n) (Fq ((F).par n) ((F).hk n)) :=
  if h : ∃ pf, ProofGood ((F).hk n) (chk PD V lam mu sigma n) x a b pf then h.choose
  else zeroProof _ _

/-- The typed decider's predicate, at the answer cut, is the typed game's. -/
theorem typedPredicate_eq (p q : CL.Detyping.Question ArTy (Fin (dim V n ((F).par n))))
    (a b : Verifier.Answers (cutVal ((F).par n))) :
    CL.Detyping.DeciderProgram.typedPredicate (typedSampler V.sampler PD lam mu sigma)
        (typedDecider PD V lam mu sigma) (arCut PD lam mu sigma) n p q a b =
      typedPred V n ((F).par n) ((F).hk n) ((F).sel n) ((F).sel' n) (chk PD V lam mu sigma n)
        (cutVal ((F).par n)) p q a b := by
  unfold CL.Detyping.DeciderProgram.typedPredicate
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_eq]
  refine ⟨fun h => (accepts_iff PD V lam mu sigma n p.1 q.1 p.2 q.2 a b).mp h.2.2,
    fun h => ⟨a.2, b.2, (accepts_iff PD V lam mu sigma n p.1 q.1 p.2 q.2 a b).mpr h⟩⟩

set_option maxRecDepth 10000 in
/-- **Completeness of answer reduction, at the answer cut.** -/
theorem arVerifier_hasPerfectPCC (hF : ShoupField PD) (hlam : 1 ≤ lam) (hmu : 1 ≤ mu)
    (hV : V.Within n (inBudget lam mu n)) (hsz : V.decider.size ≤ sigma)
    (h : V.HasPerfectPCC n (inAns lam mu n)) :
    (arVerifier PD lam mu sigma V).HasPerfectPCC n (cutVal (arPar PD lam mu sigma n)) := by
  have hpf : ∀ x (a b : Verifier.Answers (inAns lam mu n)),
      (V.seeded n (inAns lam mu n)).D ((V.sampler.cl n .alice).eval x)
        ((V.sampler.cl n .bob).eval x) a b = true →
      ProofGood ((F).hk n) (chk PD V lam mu sigma n) x a.1 b.1
        (arPf PD lam mu sigma V n x a.1 b.1) := by
    intro x a b hD
    have hex := exists_proofGood PD lam mu sigma V n hF hlam hmu hV hsz x a b hD
    rw [arPf, dif_pos hex]
    exact hex.choose_spec
  obtain ⟨R, hR, hval⟩ := exists_typedGame_perfectPCC V n ((F).par n) ((F).hk n)
    (arPf PD lam mu sigma V n) ((F).sel n) ((F).sel' n) (cutVal ((F).par n)) le_rfl h hpf
  have hμ : ∀ p q, (CL.Detyping.typedGame graph graph_nonempty
      (CL.Detyping.DeciderProgram.sourceFamily (typedSampler V.sampler PD lam mu sigma) n)
      (CL.Detyping.DeciderProgram.typedPredicate (typedSampler V.sampler PD lam mu sigma)
        (typedDecider PD V lam mu sigma) (arCut PD lam mu sigma) n)).doubled.μ p q =
      (typedGame V n ((F).par n) ((F).hk n) ((F).sel n) ((F).sel' n) (chk PD V lam mu sigma n)
        (cutVal ((F).par n))).doubled.μ (id p) (id q) := fun _ _ => rfl
  refine CL.Detyping.DeciderProgram.verifier_hasPerfectPCC graph
    (typedSampler V.sampler PD lam mu sigma) (typedDecider PD V lam mu sigma)
    (arCut PD lam mu sigma) (fun _ _ _ => trivial) graph_nonempty _ (total PD V lam mu sigma) n
    (R.relabel _ (Equiv.refl _) (Equiv.refl _)) (SyncStrategy.isPCC_relabel hR _ _ _ hμ) ?_
  refine (SyncStrategy.value_relabel R _ (Equiv.refl _) (Equiv.refl _) hμ ?_).trans hval
  intro p q a b
  change (if p.1 = false ∧ q.1 = true then
      CL.Detyping.DeciderProgram.typedPredicate (typedSampler V.sampler PD lam mu sigma)
        (typedDecider PD V lam mu sigma) (arCut PD lam mu sigma) n p.2 q.2 a b else false) =
    (if p.1 = false ∧ q.1 = true then
      typedPred V n ((F).par n) ((F).hk n) ((F).sel n) ((F).sel' n) (chk PD V lam mu sigma n)
        (cutVal ((F).par n)) p.2 q.2 a b else false)
  split_ifs
  · exact typedPredicate_eq PD lam mu sigma V n p.2 q.2 a b
  · rfl

/-- **Completeness of answer reduction** (`lem:ar-completeness`, the `completeness` clause of the
`AnswerReduction` contract, at the output bound of `arVerifier_bounds`). -/
theorem arVerifier_completeness (R : Polynomial ℕ) (hF : ShoupField PD) (hR : ParamsBound PD R) :
    ∃ (bound : Polynomial ℕ) (deg : ℕ),
      (∀ (V : Verifier (ℓ + 1)) (lam mu sigma n : ℕ), V.Within n (inBudget lam mu n) →
        V.size ≤ sigma → (arVerifier PD lam mu sigma V).Within n
          (Budget.uniform (outBound bound lam mu sigma n) (outDegree deg mu))) ∧
      ∀ (V : Verifier (ℓ + 1)) (lam mu sigma n : ℕ), 1 ≤ lam → 1 ≤ mu →
        V.Within n (inBudget lam mu n) → V.decider.size ≤ sigma →
        V.HasPerfectPCC n (inAns lam mu n) →
        (arVerifier PD lam mu sigma V).HasPerfectPCC n (outBound bound lam mu sigma n) := by
  obtain ⟨bound, deg, hW, hcut⟩ := arVerifier_bounds PD R ℓ hR
  exact ⟨bound, deg, hW, fun V lam mu sigma n hlam hmu hV hsz h =>
    Verifier.hasPerfectPCC_of_le _ (hcut lam mu sigma n)
      (arVerifier_hasPerfectPCC PD lam mu sigma V n hF hlam hmu hV hsz h)⟩

end Final

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.Tailored.AnswerReduction.ArParCore -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The parameter program of the answer-reduced verifier

Slice P4i of `planning/aldous-lyons-track.md`: the closed program `arParCore κ` that, on
`((λ, μ, σ), n)`, writes the parameters of `MIPRE.Tailored.AnsRed.Params` in unary
(`arParCore_runs`), the routine's `parCore`. Its running time is `ArParCoreCost`.

The parameters grow like a power of `Q = (λn + 1)^μ`, so no polynomial-time function of the
binary input writes them in unary; as the MIP* answer reduction's parameter routine
(`MIPRE.AnswerReduction.ParRoutine.core`), the program is a sequence of loops, each writing one
number in unary in front of the data, and polynomial-time functions of the unary data between
them. In order:

* the MIP* budgets' routine `budCore`, kept in front of the input: `Q` in binary (with the MIP*
  time bound, unused), `λ` replaced by `0` at the index `0`, so that no loop runs longer than `Q`;
* `Q`, `μ` and `σ` in unary (`pushU`);
* a polynomial-time function of the unary `Q, μ, σ` and the binary `n` (`f6`): `◇`, `oW`, `K`,
  `σ'` in unary, `T = 2^K` in binary from `K` (the bits `0^K 1`), and `(r, s)` from the window
  describer's parameter function at `(n, T, Q, σ')`;
* `r`, `s` in unary;
* `2^j` in unary, `j = size m` and `m = nIn + s` computed from the unary `Q, ◇, r, s`;
* a polynomial-time function assembling `arParams t j 17 L (K, σ')` (`f10`).
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT MIPRE.Pipeline CL.Detyping.Program
open MIPRE.AnswerReduction.ParRoutine (timesU timesU_apply bitsVal_pow map_const_toFun)

namespace ArPar

/-! ## Pushing a number in unary -/

/-- **A loop stage**: write the number `g x` in unary in front of the data `x`. -/
def pushU (g : PolyTimeFun Data ℕ) : Prog :=
  stageProg (ap₂ treePair (encoded.comp g) (PolyTimeFun.id Data)) toUnaryProg
    AnswerReduction.ParRoutine.postKeep

theorem pushU_closed (g : PolyTimeFun Data ℕ) : (pushU g).WellScoped 1 :=
  stageProg_closed _ toUnaryProg_closed _

theorem pushU_runs (g : PolyTimeFun Data ℕ) (x : Data) :
    ∃ t, (pushU g).Runs x (.cons (encode (unary (g x))) x) t := by
  obtain ⟨t, h⟩ := toUnaryProg_runs (g x)
  obtain ⟨t', h'⟩ := stageProg_runs (ap₂ treePair (encoded.comp g) (PolyTimeFun.id Data))
    toUnaryProg_closed AnswerReduction.ParRoutine.postKeep x (encode (g x)) x _ t (by simp) h
  unfold pushU
  exact ⟨t', by simpa [AnswerReduction.ParRoutine.postKeep] using h'⟩

/-! ## The unary arithmetic -/

/-- `2^{|u|}` in binary: the bits `0^{|u|} 1`. -/
def pow2F : PolyTimeFun Unary ℕ :=
  bitsValue.comp (ap₂ append (map (const false)) (const [true]))

theorem pow2F_apply (k : ℕ) : pow2F (unary k) = 2 ^ k := by
  simp only [pow2F, comp_apply, ap₂_apply, map_apply, const_apply, append_apply,
    PolyTimeFun.bitsValue_apply]
  rw [map_const_toFun, length_unary, bitsVal_pow]

/-- A unary number in binary. -/
def binF : PolyTimeFun Unary ℕ := addUnary.comp ((const 0).pair (PolyTimeFun.id Unary))

theorem binF_apply (k : ℕ) : binF (unary k) = k := by
  simp [binF]

/-- `size m` in unary, from `m` in unary. -/
def jF : PolyTimeFun Unary Unary := (map (const ())).comp (readBits.comp (encoded.comp binF))

theorem jF_apply (k : ℕ) : jF (unary k) = unary (Nat.size k) := by
  change List.map (fun _ => ()) (readBits (encode (binF (unary k)).bits)) = _
  rw [readBits_encode, binF_apply, List.map_const', Nat.size_eq_bits_len]
  rfl

/-- The input of `G6`: `σ, μ, Q` in unary and `n`. -/
abbrev I6 : Type := Unary × Unary × Unary × ℕ

/-- `◇ = (μ + 2)(Q + 4)`. -/
def dmF : PolyTimeFun I6 Unary :=
  LowDegree.DegreeArithmetic.mulUnaryProg.comp
    ((ap₂ append (fst.comp snd) (const (unary 2))).pair
      (ap₂ append (fst.comp (snd.comp snd)) (const (unary 4))))

/-- `oW = 2Q + 3◇ + 6`. -/
def oWF : PolyTimeFun I6 Unary :=
  ap₂ append (ap₂ append (ap₂ append (fst.comp (snd.comp snd)) (fst.comp (snd.comp snd)))
    ((timesU 3).comp dmF)) (const (unary 6))

/-- `K = E₁ (μ + 1)(oW + Q + 4)`. -/
def kF (κ : Params.ArConsts) : PolyTimeFun I6 Unary :=
  LowDegree.DegreeArithmetic.mulUnaryProg.comp
    (((timesU κ.E₁).comp (ap₂ append (fst.comp snd) (const (unary 1)))).pair
      (ap₂ append (ap₂ append oWF (fst.comp (snd.comp snd))) (const (unary 4))))

/-- `σ' = c₀ + 5σ + 4(Q + ◇) + 8`. -/
def sigF (κ : Params.ArConsts) : PolyTimeFun I6 Unary :=
  ap₂ append (ap₂ append (ap₂ append (const (unary κ.c₀)) ((timesU 5).comp fst))
    ((timesU 4).comp (ap₂ append (fst.comp (snd.comp snd)) dmF))) (const (unary 8))

/-- The window describer's `(r, s)` at `(n, T, Q, σ')`, `T = 2^K`. -/
def rsF (κ : Params.ArConsts) : PolyTimeFun I6 (ℕ × ℕ) :=
  windowDescriber.params.comp ((snd.comp (snd.comp snd)).pair ((pow2F.comp (kF κ)).pair
    ((binF.comp (fst.comp (snd.comp snd))).pair (binF.comp (sigF κ)))))

/-- The output of `G6`: `(r, s)` in binary, then `K`, `σ'`, `Q`, `◇` in unary. -/
abbrev Z6 : Type := (ℕ × ℕ) × Unary × Unary × Unary × Unary

/-- **The middle function**: `(σ, μ, Q, n) ↦ ((r, s), K, σ', Q, ◇)`. -/
def G6 (κ : Params.ArConsts) : PolyTimeFun I6 Z6 :=
  (rsF κ).pair ((kF κ).pair ((sigF κ).pair ((fst.comp (snd.comp snd)).pair dmF)))

section Apply

variable (κ : Params.ArConsts) (lam mu sigma n : ℕ)

theorem dmF_apply : dmF (unary sigma, unary mu, unary (Params.pQ lam mu n), n) =
    unary (Params.pDm lam mu n) := by
  apply unary_ext
  simp [dmF]

theorem oWF_apply : oWF (unary sigma, unary mu, unary (Params.pQ lam mu n), n) =
    unary (Params.pOW lam mu n) := by
  apply unary_ext
  simp only [oWF, ap₂_apply, append_apply, comp_apply, fst_apply, snd_apply, const_apply,
    timesU_apply, dmF_apply, List.length_append, length_unary]

theorem kF_apply : kF κ (unary sigma, unary mu, unary (Params.pQ lam mu n), n) =
    unary (Params.pK κ lam mu n) := by
  apply unary_ext
  simp only [kF, comp_apply, pair_apply, ap₂_apply, append_apply, fst_apply, snd_apply,
    const_apply, timesU_apply, oWF_apply, LowDegree.DegreeArithmetic.mulUnaryProg_apply,
    List.length_append, length_unary]

theorem sigF_apply : sigF κ (unary sigma, unary mu, unary (Params.pQ lam mu n), n) =
    unary (Params.pSig κ lam mu sigma n) := by
  apply unary_ext
  simp only [sigF, comp_apply, ap₂_apply, append_apply, fst_apply, snd_apply,
    const_apply, timesU_apply, dmF_apply, List.length_append, length_unary]

theorem rsF_apply : rsF κ (unary sigma, unary mu, unary (Params.pQ lam mu n), n) =
    (Params.pR κ lam mu sigma n, Params.pS κ lam mu sigma n) := by
  simp only [rsF, comp_apply, pair_apply, fst_apply, snd_apply, kF_apply, sigF_apply,
    pow2F_apply, binF_apply, windowDescriber.params_eq]

/-- The value of the middle function. -/
abbrev z6 : Z6 :=
  ((Params.pR κ lam mu sigma n, Params.pS κ lam mu sigma n), unary (Params.pK κ lam mu n),
    unary (Params.pSig κ lam mu sigma n), unary (Params.pQ lam mu n), unary (Params.pDm lam mu n))

theorem G6_apply : G6 κ (unary sigma, unary mu, unary (Params.pQ lam mu n), n) =
    z6 κ lam mu sigma n := by
  simp only [G6, pair_apply, rsF_apply, kF_apply, sigF_apply, dmF_apply, comp_apply, fst_apply,
    snd_apply]

end Apply

/-- `m = nIn + s` in unary, from `(Q, ◇, r, s)` in unary. -/
def mF : PolyTimeFun (Unary × Unary × Unary × Unary) Unary :=
  let uQ := fst
  let udm := fst.comp snd
  let ur := fst.comp (snd.comp snd)
  let us := snd.comp (snd.comp snd)
  let uoW := ap₂ append (ap₂ append (ap₂ append uQ uQ) ((timesU 3).comp udm)) (const (unary 6))
  ap₂ append (ap₂ append (ap₂ append (ap₂ append (ap₂ append (ap₂ append uQ (const (unary 1)))
    (ap₂ append uQ (const (unary 1)))) (ap₂ append uoW (const (unary 1)))) ((timesU 3).comp ur))
    (const (unary 6))) us

theorem mF_apply (L : PcpDims) : mF (unary L.ℓ, unary L.dm, unary L.r, unary L.s) = unary L.m := by
  apply unary_ext
  simp only [mF, ap₂_apply, append_apply, comp_apply, fst_apply, snd_apply, const_apply,
    timesU_apply, List.length_append, length_unary, PcpDims.m, PcpDims.nIn, PcpDims.oW]

/-- The input of the last function: `2^j, s, r, K, σ', Q, ◇` in unary. -/
abbrev I10 : Type := Unary × Unary × Unary × Unary × Unary × Unary × Unary

/-- **The last function**: the parameters, from `(2^j, s, r, K, σ', Q, ◇)` in unary. -/
def G10 (κ : Params.ArConsts) : PolyTimeFun I10 ArParams :=
  let u2j := fst
  let us := fst.comp snd
  let ur := fst.comp (snd.comp snd)
  let uK := fst.comp (snd.comp (snd.comp snd))
  let uS := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  let uQ := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  let udm := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  let uj := jF.comp (mF.comp (uQ.pair (udm.pair (ur.pair us))))
  let ut := (timesU κ.E₂).comp (ap₂ append (ap₂ append (ap₂ append uj ur) uQ) (const (unary 1)))
  ut.pair (uj.pair (u2j.pair ((const (unary Params.pD)).pair (uQ.pair (udm.pair (ur.pair
    (us.pair (encoded.comp (uK.pair uS)))))))))

/-- `mF` at the PCP's dimensions, with `ℓ = Q`. -/
theorem mF_pL (κ : Params.ArConsts) (lam mu sigma n : ℕ) :
    mF (unary (Params.pQ lam mu n), unary (Params.pDm lam mu n), unary (Params.pR κ lam mu sigma n),
      unary (Params.pS κ lam mu sigma n)) = unary (Params.pL κ lam mu sigma n).m := by
  have h := mF_apply (Params.pL κ lam mu sigma n)
  rw [Params.pL_ℓ, Params.pL_dm, Params.pL_r, Params.pL_s] at h
  exact h

theorem G10_apply (κ : Params.ArConsts) (lam mu sigma n : ℕ) :
    G10 κ (unary (2 ^ Params.pJ κ lam mu sigma n), unary (Params.pS κ lam mu sigma n),
      unary (Params.pR κ lam mu sigma n), unary (Params.pK κ lam mu n),
      unary (Params.pSig κ lam mu sigma n), unary (Params.pQ lam mu n),
      unary (Params.pDm lam mu n)) =
    arParams (Params.pTw κ lam mu sigma n) (Params.pJ κ lam mu sigma n) Params.pD
      (Params.pL κ lam mu sigma n) (Params.pExtra κ lam mu sigma n) := by
  simp only [G10, pair_apply, comp_apply, fst_apply, snd_apply, const_apply, encoded_apply,
    mF_pL, jF_apply, arParams, Params.pExtra, Params.pL_ℓ, Params.pL_dm, Params.pL_r,
    Params.pL_s, Prod.mk.injEq, and_true]
  apply unary_ext
  simp only [timesU_apply, ap₂_apply, append_apply, const_apply, List.length_append,
    length_unary, Params.pTw, Params.pJ, comp_apply, fst_apply, snd_apply, pair_apply, mF_pL,
    jF_apply]

/-! ## The data between the stages -/

/-- `Q` in binary, after the budgets' routine. -/
def gQ : PolyTimeFun Data ℕ := readNat.comp (treeHead.comp treeHead)
/-- `μ`, after `Q` in unary. -/
def gMu : PolyTimeFun Data ℕ :=
  readNat.comp (treeHead.comp (treeTail.comp (treeHead.comp (treeTail.comp treeTail))))
/-- `σ`, after `μ` in unary. -/
def gSig : PolyTimeFun Data ℕ :=
  readNat.comp (treeTail.comp (treeTail.comp (treeHead.comp (treeTail.comp (treeTail.comp
    treeTail)))))

/-- The middle stage: `(σ, μ, Q, n)` read, then `G6`. -/
def f6 (κ : Params.ArConsts) : PolyTimeFun Data Data :=
  encoded.comp ((G6 κ).comp ((readUnary.comp (fieldAt 0)).pair ((readUnary.comp (fieldAt 1)).pair
    ((readUnary.comp (fieldAt 2)).pair (readNat.comp (tailAt 5))))))

/-- `r`, after the middle stage. -/
def gR : PolyTimeFun Data ℕ := readNat.comp (treeHead.comp treeHead)
/-- `s`, after `r` in unary. -/
def gS : PolyTimeFun Data ℕ := readNat.comp (treeTail.comp (treeHead.comp treeTail))
/-- `2^j`, after `s` in unary. -/
def g2J : PolyTimeFun Data ℕ :=
  (pow2F.comp (jF.comp mF)).comp ((readUnary.comp (fieldAt 5)).pair ((readUnary.comp
    (tailAt 6)).pair ((readUnary.comp (fieldAt 1)).pair (readUnary.comp (fieldAt 0)))))

/-- The last stage: `(2^j, s, r, K, σ', Q, ◇)` read, then `G10`. -/
def f10 (κ : Params.ArConsts) : PolyTimeFun Data Data :=
  encoded.comp ((G10 κ).comp ((readUnary.comp (fieldAt 0)).pair ((readUnary.comp
    (fieldAt 1)).pair ((readUnary.comp (fieldAt 2)).pair ((readUnary.comp (fieldAt 4)).pair
      ((readUnary.comp (fieldAt 5)).pair ((readUnary.comp (fieldAt 6)).pair
        (readUnary.comp (tailAt 7)))))))))

section Data

variable (κ : Params.ArConsts) (lam mu sigma n : ℕ)

/-- The input. -/
abbrev x0 : Data := encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ)
/-- After the budgets' routine. -/
abbrev x1 : Data :=
  .cons (encode (AnswerReduction.arQ lam mu n, AnswerReduction.tPcp lam mu n)) (x0 lam mu sigma n)
/-- After `Q` in unary. -/
abbrev x2 : Data := .cons (encode (unary (Params.pQ lam mu n))) (x1 lam mu sigma n)
/-- After `μ` in unary. -/
abbrev x3 : Data := .cons (encode (unary mu)) (x2 lam mu sigma n)
/-- After `σ` in unary. -/
abbrev x4 : Data := .cons (encode (unary sigma)) (x3 lam mu sigma n)
/-- After the middle stage. -/
abbrev y6 : Data := encode (z6 κ lam mu sigma n)
/-- After `r` in unary. -/
abbrev y7 : Data := .cons (encode (unary (Params.pR κ lam mu sigma n))) (y6 κ lam mu sigma n)
/-- After `s` in unary. -/
abbrev y8 : Data := .cons (encode (unary (Params.pS κ lam mu sigma n))) (y7 κ lam mu sigma n)
/-- After `2^j` in unary. -/
abbrev y9 : Data :=
  .cons (encode (unary (2 ^ Params.pJ κ lam mu sigma n))) (y8 κ lam mu sigma n)

theorem gQ_apply : gQ (x1 lam mu sigma n) = Params.pQ lam mu n := by
  simp [gQ, encode_prod, readNat_encode]

theorem gMu_apply : gMu (x2 lam mu sigma n) = mu := by
  simp [gMu, encode_prod, readNat_encode]

theorem gSig_apply : gSig (x3 lam mu sigma n) = sigma := by
  simp [gSig, encode_prod, readNat_encode]

theorem f6_apply : f6 κ (x4 lam mu sigma n) = y6 κ lam mu sigma n := by
  simp only [f6, comp_apply, pair_apply, fieldAt, tailAt, treeHead_cons, treeTail_cons,
    PolyTimeFun.id_apply, encode_prod, readUnary_encode, readNat_encode, encoded_apply, G6_apply]

theorem gR_apply : gR (y6 κ lam mu sigma n) = Params.pR κ lam mu sigma n := by
  simp [gR, encode_prod, readNat_encode]

theorem gS_apply : gS (y7 κ lam mu sigma n) = Params.pS κ lam mu sigma n := by
  simp [gS, encode_prod, readNat_encode]

theorem g2J_apply : g2J (y8 κ lam mu sigma n) = 2 ^ Params.pJ κ lam mu sigma n := by
  simp only [g2J, comp_apply, pair_apply, fieldAt, tailAt, treeHead_cons, treeTail_cons,
    PolyTimeFun.id_apply, encode_prod, readUnary_encode, mF_pL, jF_apply, pow2F_apply]

theorem f10_apply : f10 κ (y9 κ lam mu sigma n) =
    encode (arParams (Params.pTw κ lam mu sigma n) (Params.pJ κ lam mu sigma n) Params.pD
      (Params.pL κ lam mu sigma n) (Params.pExtra κ lam mu sigma n)) := by
  simp only [f10, comp_apply, pair_apply, fieldAt, tailAt, treeHead_cons, treeTail_cons,
    PolyTimeFun.id_apply, encode_prod, readUnary_encode, encoded_apply]
  rw [G10_apply]

end Data

/-- The budgets' stage: the MIP* budgets' routine, its output kept in front of the input. -/
def budStage : Prog :=
  stageProg (ap₂ treePair (PolyTimeFun.id Data) (PolyTimeFun.id Data))
    AnswerReduction.ParRoutine.budCore AnswerReduction.ParRoutine.postKeep

theorem budStage_closed : budStage.WellScoped 1 :=
  stageProg_closed _ AnswerReduction.ParRoutine.budCore_closed _

/-- The stages after the budgets'. -/
def tailProg (κ : Params.ArConsts) : Prog :=
  seqProg (pushU gQ) <| seqProg (pushU gMu) <| seqProg (pushU gSig) <|
  seqProg (f6 κ).code <| seqProg (pushU gR) <| seqProg (pushU gS) <|
  seqProg (pushU g2J) (f10 κ).code

theorem tailProg_closed (κ : Params.ArConsts) : (tailProg κ).WellScoped 1 :=
  seqProg_closed (pushU_closed _) <| seqProg_closed (pushU_closed _) <|
  seqProg_closed (pushU_closed _) <| seqProg_closed (PolyTimeFun.closed _) <|
  seqProg_closed (pushU_closed _) <| seqProg_closed (pushU_closed _) <|
  seqProg_closed (pushU_closed _) (PolyTimeFun.closed _)

end ArPar

open ArPar

/-- **The parameter program of the answer-reduced verifier**, on `((λ, μ, σ), n)`. -/
def arParCore (κ : Params.ArConsts) : Prog := seqProg budStage (tailProg κ)

theorem arParCore_closed (κ : Params.ArConsts) : (arParCore κ).WellScoped 1 :=
  seqProg_closed budStage_closed (tailProg_closed κ)

open AnswerReduction.ParRoutine in
/-- **The parameter program computes the parameters.** -/
theorem arParCore_runs (κ : Params.ArConsts) (lam mu sigma n : ℕ) :
    ∃ τ, (arParCore κ).Runs (encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ))
      (encode (arParams (Params.pTw κ lam mu sigma n) (Params.pJ κ lam mu sigma n) Params.pD
        (Params.pL κ lam mu sigma n) (Params.pExtra κ lam mu sigma n))) τ := by
  obtain ⟨tb, hb⟩ := AnswerReduction.budCore_runs lam mu sigma n
  obtain ⟨s1, S1⟩ := stageProg_runs (ap₂ treePair (PolyTimeFun.id Data) (PolyTimeFun.id Data))
    budCore_closed postKeep (x0 lam mu sigma n) (x0 lam mu sigma n) (x0 lam mu sigma n) _ tb
    (by simp) hb
  simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S1
  have S2 := pushU_runs gQ (x1 lam mu sigma n)
  rw [gQ_apply] at S2
  have S3 := pushU_runs gMu (x2 lam mu sigma n)
  rw [gMu_apply] at S3
  have S4 := pushU_runs gSig (x3 lam mu sigma n)
  rw [gSig_apply] at S4
  obtain ⟨t5, -, S5⟩ := (f6 κ).computes (x4 lam mu sigma n)
  rw [encode_data, f6_apply] at S5
  have S6 := pushU_runs gR (y6 κ lam mu sigma n)
  rw [gR_apply] at S6
  have S7 := pushU_runs gS (y7 κ lam mu sigma n)
  rw [gS_apply] at S7
  have S8 := pushU_runs g2J (y8 κ lam mu sigma n)
  rw [g2J_apply] at S8
  obtain ⟨t9, -, S9⟩ := (f10 κ).computes (y9 κ lam mu sigma n)
  rw [encode_data, f10_apply] at S9
  have c := fun g => pushU_closed g
  exact seq_runs (tailProg_closed κ) ⟨_, S1⟩ <|
    seq_runs (seqProg_closed (c _) <| seqProg_closed (c _) <|
      seqProg_closed (PolyTimeFun.closed _) <| seqProg_closed (c _) <| seqProg_closed (c _) <|
      seqProg_closed (c _) (PolyTimeFun.closed _)) S2 <|
    seq_runs (seqProg_closed (c _) <| seqProg_closed (PolyTimeFun.closed _) <|
      seqProg_closed (c _) <| seqProg_closed (c _) <| seqProg_closed (c _) (PolyTimeFun.closed _))
      S3 <|
    seq_runs (seqProg_closed (PolyTimeFun.closed _) <|
      seqProg_closed (c _) <| seqProg_closed (c _) <| seqProg_closed (c _) (PolyTimeFun.closed _))
      S4 <|
    seq_runs (seqProg_closed (c _) <| seqProg_closed (c _) <| seqProg_closed (c _)
      (PolyTimeFun.closed _)) ⟨_, S5⟩ <|
    seq_runs (seqProg_closed (c _) <| seqProg_closed (c _) (PolyTimeFun.closed _)) S6 <|
    seq_runs (seqProg_closed (c _) (PolyTimeFun.closed _)) S7 <|
    seq_runs (PolyTimeFun.closed _) S8 ⟨_, S9⟩

end MIPRE.Tailored.AnsRed.Typed

end

end

/- MIPRE.Background.Tailored.AnswerReduction.ArCirc -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The circuit function of the answer reduction

Slice P4i of `planning/aldous-lyons-track.md`: the circuit function of the routine, in polynomial
time (`arCircF`). From the input verifier's programs, the index, the parameters and a seed's two
questions, it computes the window describer's description of the output indicator `L*` at the
parameters `(ℓ, ◇)` — the windows `ℓ + 1, ℓ + 1, oW + 1`, the program of `L*` (from a
polynomial-time builder `B` of `L*`'s program at constant parameters), `T = 2^K`, `Q = ℓ` and
`σ'`, read from the parameters' data — then pads it to the gate count `s`. At the routine's
parameters it is the circuit `Params.arCirc` of the honest PCPs' hypotheses (`arCircF_apply`);
it is well formed with the PCP's inputs and `s` gates (`arCircF_wf`, `arCircF_inputs`,
`arCircF_size`).
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT TM.CookLevin.Desc

variable (B : PolyTimeFun ((Prog × Prog) × (Unary × Unary)) Prog)

/-- **The circuit function**, from a builder `B` of the output indicator's program. -/
def arCircF : PolyTimeFun CircIn Circuit :=
  let Vp : PolyTimeFun CircIn (Prog × Prog × Prog) := fst
  let L : PolyTimeFun CircIn Prog := fst.comp (snd.comp Vp)
  let P : PolyTimeFun CircIn Prog := snd.comp (snd.comp Vp)
  let n : PolyTimeFun CircIn ℕ := fst.comp (snd.comp snd)
  let par : PolyTimeFun CircIn ArParams := fst.comp (snd.comp (snd.comp snd))
  let x : PolyTimeFun CircIn BitStr := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  let y : PolyTimeFun CircIn BitStr := snd.comp (snd.comp (snd.comp (snd.comp snd)))
  let lu : PolyTimeFun CircIn Unary := pL.comp par
  let du : PolyTimeFun CircIn Unary := pDm.comp par
  let su : PolyTimeFun CircIn Unary := pS.comp par
  let e : PolyTimeFun CircIn Data := pE.comp par
  let Ku : PolyTimeFun CircIn Unary := AnswerReduction.readU.comp (treeHead.comp e)
  let σu : PolyTimeFun CircIn Unary := AnswerReduction.readU.comp (treeTail.comp e)
  let ua : PolyTimeFun CircIn Unary := addU.comp (lu.pair (const (unary 1)))
  let oWu : PolyTimeFun CircIn Unary :=
    addU.comp ((addU.comp (lu.pair lu)).pair (addU.comp ((nsmulU 3).comp du |>.pair
      (const (unary 6)))))
  let uc : PolyTimeFun CircIn Unary := addU.comp (oWu.pair (const (unary 1)))
  let prog : PolyTimeFun CircIn Prog := B.comp ((L.pair P).pair (lu.pair du))
  let inp : PolyTimeFun CircIn Desc6Input :=
    (ua.pair (ua.pair uc)).pair ((prog.pair (n.pair ((pow2P.comp Ku).pair
      ((PolyTimeFun.unaryToBin.comp lu).pair (PolyTimeFun.unaryToBin.comp σu))))).pair
        (x.pair y))
  Circuit.padToProg.comp ((windowDescriber.describe.comp inp).pair su)

variable {B}

theorem unary_add_one (k : ℕ) : unary k ++ unary 1 = unary (k + 1) :=
  unary_ext (by simp)

set_option maxRecDepth 100000 in
/-- **At the routine's parameters, the circuit function computes `Params.arCirc`.** -/
theorem arCircF_apply (hB : ∀ L P p, B ((L, P), p) = lstarProg (const p) L P)
    (κ : Params.ArConsts) (V : Prog × Prog × Prog) (lam mu sigma n : ℕ) (x y : BitStr) :
    arCircF B (V, (lam, mu, sigma), n, arParams (Params.pTw κ lam mu sigma n)
      (Params.pJ κ lam mu sigma n) Params.pD (Params.pL κ lam mu sigma n)
      (Params.pExtra κ lam mu sigma n), x, y) =
      Params.arCirc κ lam mu sigma n V.2.1 V.2.2 x y := by
  obtain ⟨S, L, P⟩ := V
  have hoW : unary (Params.pEll lam mu n) ++ unary (Params.pEll lam mu n) ++
      (unary (3 * Params.pDm lam mu n) ++ unary 6) ++ unary 1 =
      unary (Params.pOW lam mu n + 1) := unary_ext (by simp; unfold Params.pOW; ring)
  have h3 : ∀ k, nsmulU 3 (unary k) = unary (3 * k) := fun k => unary_ext (by simp)
  simp only [arCircF, comp_apply, pair_apply, fst_apply, snd_apply, const_apply, pL_arParams,
    pDm_arParams, pS_arParams, pE_arParams, Params.pL_ℓ, Params.pL_dm, Params.pL_s,
    Params.pExtra, encode_prod, treeHead_cons, treeTail_cons, AnswerReduction.readU_encode,
    addU_apply, h3, unary_add_one, hoW, hB, Circuit.padToProg_apply, length_unary, pow2P_apply,
    PolyTimeFun.unaryToBin_apply]
  rfl

theorem arCircF_wf (inp : CircIn) : (arCircF B inp).WellFormed := by
  simp only [arCircF, comp_apply, pair_apply, Circuit.padToProg_apply]
  exact Circuit.wellFormed_padTo (windowDescriber.wellFormed _) _

theorem arCircF_inputs (hB : ∀ L P p, B ((L, P), p) = lstarProg (const p) L P)
    (κ : Params.ArConsts) (V : Prog × Prog × Prog) (lam mu sigma n : ℕ) (x y : BitStr) :
    (arCircF B (V, (lam, mu, sigma), n, arParams (Params.pTw κ lam mu sigma n)
      (Params.pJ κ lam mu sigma n) Params.pD (Params.pL κ lam mu sigma n)
      (Params.pExtra κ lam mu sigma n), x, y)).inputs = (Params.pL κ lam mu sigma n).nIn := by
  rw [arCircF_apply hB]
  exact Params.arCirc_inputs κ lam mu sigma n _ _ _ _

theorem arCircF_size (hB : ∀ L P p, B ((L, P), p) = lstarProg (const p) L P)
    (κ : Params.ArConsts) (V : Prog × Prog × Prog) (lam mu sigma n : ℕ) (x y : BitStr) :
    (arCircF B (V, (lam, mu, sigma), n, arParams (Params.pTw κ lam mu sigma n)
      (Params.pJ κ lam mu sigma n) Params.pD (Params.pL κ lam mu sigma n)
      (Params.pExtra κ lam mu sigma n), x, y)).size = (Params.pL κ lam mu sigma n).s := by
  rw [arCircF_apply hB]
  exact Params.arCirc_size κ lam mu sigma n _ _ _ _

end MIPRE.Tailored.AnsRed.Typed

end

end

/- MIPRE.Background.Tailored.AnswerReduction.ArLpField -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Field equations as constraints, as programs

Slice P4h of `planning/aldous-lyons-track.md`: the generic part of the answer-reduced verifier's
linear-constraints processor. Every check of the answer-reduced game is a list of field equations
`E(z) = κ` over `F_{2^t}` on the answer bits `z`, each giving `t` constraints (`eqsCons`): the
coordinates of `E` at the unit vectors of the bits, then those of `κ` (`fieldChecks_toCon`).
A program computing `E(z)` for every `z` therefore computes the constraints, by running on the unit
vectors and transposing (`fieldConsF`, `fieldConsF_eq`); `eqsConsF` does it for an indexed list of
equations (`eqsConsF_eq`). This is how the introspection stage computes its Pauli constraints
(`MIPRE.Tailored.Intro.PauliConsProg.fieldCons`), here with targets.

A field element in the answer bits is a window of `t` bits (`window`, `toBits_elt`), read by
`windowF`.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.Tailored.Intro

variable {t : ℕ} {ht : 1 ≤ t}

/-! ## Windows -/

/-- **The `t` bits of a string from position `o`**, bits beyond the string read as `0`. -/
def window (z : BitStr) (o t : ℕ) : BitStr := List.ofFn fun i : Fin t => z.getD (o + i) false

@[simp] theorem length_window (z : BitStr) (o t : ℕ) : (window z o t).length = t := by
  simp [window]

/-- **The bits of the field element at position `o`** are the window there. -/
theorem toBits_elt (z : BitStr) (o : ℕ) :
    (shoupBinField t ht).toBits (elt t ht z o) = window z o t := by
  rw [PauliHideProg.toBits_eq_vectorBits, elt, LinearEquiv.apply_symm_apply]
  simp only [BinaryLinear.vectorBits, BinaryLinear.bit_ofBool, window]

/-- The window program, on `(t, o, z)` with `t` and `o` in unary. -/
def windowF : PolyTimeFun (Unary × Unary × BitStr) BitStr :=
  take.comp ((append.comp ((drop.comp ((snd.comp snd).pair (fst.comp snd))).pair
    (replicate.comp (fst.pair (const false))))).pair fst)

theorem windowF_apply (t o : ℕ) (z : BitStr) : windowF (unary t, unary o, z) = window z o t := by
  simp only [windowF, comp_apply, pair_apply, fst_apply, snd_apply, take_apply, drop_apply,
    append_apply, replicate_apply, const_apply, length_unary]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [length_window] at h2
  simp only [List.getElem_take, window, List.getElem_ofFn, List.getD_eq_getElem?_getD]
  by_cases h : o + i < z.length
  · rw [List.getElem_append_left (by simp; omega), List.getElem_drop,
      List.getElem?_eq_getElem h, Option.getD_some]
  · rw [List.getElem_append_right (by simp; omega), List.getElem_replicate,
      List.getElem?_eq_none (by omega), Option.getD_none]

/-! ## Constraints from values at the unit vectors -/

section Cons

variable {I : Type} [SizedEncoding I]

/-- **The constraints of a field equation**, from a program computing its value at every string
of answer bits and one computing its target: coordinate `s` of the values at the `N` unit
vectors, then coordinate `s` of the target, for `s < t`. -/
def fieldConsF (uT uN : PolyTimeFun I Unary) (val : PolyTimeFun (I × BitStr) BitStr)
    (κ : PolyTimeFun I BitStr) : PolyTimeFun I (List BitStr) :=
  let rows := BinaryLinear.transposeBitsProg.comp (uT.pair ((mapWith (val.comp (snd.pair fst))).comp
    ((BinaryLinear.identityBitsProg.comp uN).pair (PolyTimeFun.id _))))
  (map (append.comp (fst.pair (PolyTimeFun.cons snd (const []))))).comp (zip.comp (rows.pair κ))

theorem range_map_unitBits (N : ℕ) (g : BitStr → BitStr) :
    (BinaryLinear.identityBits N).map g =
      List.ofFn fun p : Fin N => g (BinaryLinear.unitBits N p) := by
  apply List.ext_getElem (by simp [BinaryLinear.identityBits])
  intro i h1 h2
  simp [BinaryLinear.identityBits]

/-- **A program of the values of a field equation computes its constraints.** -/
theorem fieldConsF_eq (uT uN : PolyTimeFun I Unary) (val : PolyTimeFun (I × BitStr) BitStr)
    (κ : PolyTimeFun I BitStr) {inp : I} {N : ℕ} (hT : uT inp = unary t)
    (hN : uN inp = unary N) (E : (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier)
    (c : (shoupBinField t ht).carrier)
    (hval : ∀ z : BitStr, z.length = N →
      val (inp, z) = (shoupBinField t ht).toBits (E (Intro.bitVec N z)))
    (hκ : κ inp = (shoupBinField t ht).toBits c) :
    fieldConsF uT uN val κ inp = (fieldChecks t ht E c).map LinCheck.toCon := by
  rw [PauliConsUnit.fieldChecks_toCon]
  have hu : ∀ p : Fin N, val (inp, BinaryLinear.unitBits N p) =
      (shoupBinField t ht).toBits (E (PauliHideProg.unitV p)) := by
    intro p
    rw [hval _ (by simp [BinaryLinear.unitBits]), PauliConsUnit.bitVec_unitBits]
  simp only [fieldConsF, comp_apply, pair_apply, id_apply, mapWith_apply, hT, hN, hκ,
    BinaryLinear.identityBitsProg, congr_apply, length_unary, fst_apply, snd_apply,
    BinaryLinear.transposeBitsProg_apply, zip_apply, map_apply]
  rw [range_map_unitBits N (fun u => val (inp, u))]
  simp only [hu, BinaryLinear.transposeBits]
  apply List.ext_getElem (by simp [BinField.length_toBits])
  intro s h1 h2
  simp only [List.length_ofFn] at h2
  have hs : s < ((shoupBinField t ht).toBits c).length := by
    rw [BinField.length_toBits]; exact h2
  simp only [List.getElem_map, List.getElem_zip, List.getElem_range, List.getElem_ofFn,
    comp_apply, pair_apply, append_apply, fst_apply, snd_apply, cons_apply, const_apply,
    List.map_ofFn]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hs, Option.getD_some]
  rfl

/-- **The constraints of an indexed list of field equations**: those of each equation, in the
order of the indices. -/
def eqsConsF {J : Type} [SizedEncoding J] (uT uN : PolyTimeFun I Unary)
    (idx : PolyTimeFun I (List J)) (val : PolyTimeFun ((J × I) × BitStr) BitStr)
    (κ : PolyTimeFun (J × I) BitStr) : PolyTimeFun I (List BitStr) :=
  flatMapR (fieldConsF (uT.comp snd) (uN.comp snd) val κ) idx

/-- **Programs of the values of indexed field equations compute their constraints.** -/
theorem eqsConsF_eq {J : Type} [SizedEncoding J] (uT uN : PolyTimeFun I Unary)
    (idx : PolyTimeFun I (List J)) (val : PolyTimeFun ((J × I) × BitStr) BitStr)
    (κ : PolyTimeFun (J × I) BitStr) {inp : I} {N : ℕ} (hT : uT inp = unary t)
    (hN : uN inp = unary N) {is : List J} (hidx : idx inp = is)
    (E : J → (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier)
    (c : J → (shoupBinField t ht).carrier)
    (hval : ∀ i ∈ is, ∀ z : BitStr, z.length = N →
      val ((i, inp), z) = (shoupBinField t ht).toBits (E i (Intro.bitVec N z)))
    (hκ : ∀ i ∈ is, κ (i, inp) = (shoupBinField t ht).toBits (c i)) :
    eqsConsF uT uN idx val κ inp = eqsCons t ht (is.map fun i => (E i, c i)) := by
  simp only [eqsConsF, flatMapR_apply, hidx, eqsCons, List.flatMap_map, List.map_flatMap]
  apply List.flatMap_congr
  intro i hi
  exact fieldConsF_eq _ _ val κ (by simpa using hT) (by simpa using hN) (E i) (c i)
    (hval i hi) (hκ i hi)

end Cons

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.ArLpLd -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The low-degree checks, as programs

Slice P4h of `planning/aldous-lyons-track.md`: the constraints of the low-degree checks of the
answer-reduced game (`Typed.ldCons`) computed by a program from the parameters, the two
questions' low-degree bits and the layout of the answers.

* `ldEqF`: the equations that two answers agree codeword by codeword (`ldEq`), each the
  difference of two windows (`ldEqF_eq`).
* `ldLineF`: the equations that the line polynomials, evaluated at a parameter, are the point
  values (`ldLine`), by Horner's rule (`ldLineF_eq`).
* `ldConsF`: the low-degree checks at two questions of one role, by the pair of types
  (`ldConsF_eq`). A question's low-degree vector is read from the last bits of its vector part
  in runs of blocks (`blocks1_ldPart`): the point, the direction, the seed. The selected
  direction of an axis-parallel line is the seed's block (`selectorProg`), the point-on-line
  guard is `memberProg`, the line parameter `parameterProg`, the introspection stage's programs.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.LowDegree.BinaryPolynomial
  MIPRE.Tailored.Intro MIPRE.Introspection.FieldLineCheck
  MIPRE.Introspection.FieldPolynomialProgram MIPRE.AnswerReduction.StageProg

variable {t : ℕ} {ht : 1 ≤ t}

/-! ## Field elements of the answer bits -/

theorem window_eq_fldAt {N : ℕ} (z : BitStr) (hz : z.length ≤ N) (o : ℕ) :
    window z o t = (shoupBinField t ht).toBits (fldAt t ht N o (Intro.bitVec N z)) := by
  rw [fldAt_bitVec z hz, toBits_elt]

theorem zeros_eq (t : ℕ) (ht : 1 ≤ t) :
    List.replicate t false = (shoupBinField t ht).toBits 0 :=
  (PauliConsUnit.toBits_zero t ht).symm

/-- `(u, v) ↦ u v` in unary. -/
abbrev mulU : PolyTimeFun (Unary × Unary) Unary := LowDegree.DegreeArithmetic.mulUnaryProg

@[simp] theorem mulU_apply (a b : ℕ) : mulU (unary a, unary b) = unary (a * b) := by
  simp [mulU, LowDegree.DegreeArithmetic.mulUnaryProg_apply, length_unary]

@[simp] theorem append_unary (a b : ℕ) : append (unary a, unary b) = unary (a + b) := by
  rw [append_apply]
  exact (List.replicate_add a b ()).symm

theorem unary_append_unary (a b : ℕ) : unary a ++ unary b = unary (a + b) :=
  (List.replicate_add a b ()).symm

/-! ## Equal codewords -/

/-- The pairs `(c, e)` with `c < k` and `e < n`, in unary, `c` major. -/
def pairsF : PolyTimeFun (Unary × Unary) (List (Unary × Unary)) :=
  flatMapR (mapR ((fst.comp snd).pair fst) (rangeU.comp (snd.comp snd))) (rangeU.comp fst)

theorem pairsF_apply (k n : ℕ) : pairsF (unary k, unary n) =
    (List.range k).flatMap fun c => (List.range n).map fun e => (unary c, unary e) := by
  simp only [pairsF, flatMapR_apply, mapR_apply, comp_apply, fst_apply, snd_apply, pair_apply,
    rangeU_apply, length_unary, List.flatMap_map, List.map_map]
  rfl

/-- The input of the equality equations: `t`, `k`, the number `n` of coefficients, `Na`, `N`. -/
abbrev EqIn : Type := Unary × Unary × Unary × Unary × Unary

/-- **The equality equations** `ldEq`, as a program: at `(c, e)`, the window of the first answer
at `(c n + e) t` plus that of the second at `Na + (c n + e) t`. -/
def ldEqF : PolyTimeFun EqIn (List BitStr) :=
  let inp : PolyTimeFun (((Unary × Unary) × EqIn) × BitStr) EqIn := snd.comp fst
  let o := mulU.comp ((ap₂ append (mulU.comp ((fst.comp (fst.comp fst)).pair
    (fst.comp (snd.comp (snd.comp inp))))) (snd.comp (fst.comp fst))).pair (fst.comp inp))
  let w (off : PolyTimeFun (((Unary × Unary) × EqIn) × BitStr) Unary) :=
    windowF.comp ((fst.comp inp).pair (off.pair snd))
  eqsConsF fst (snd.comp (snd.comp (snd.comp snd)))
    (pairsF.comp ((fst.comp snd).pair (fst.comp (snd.comp snd))))
    (xorBitsProg.comp ((w o).pair (w (ap₂ append (fst.comp (snd.comp (snd.comp (snd.comp inp))))
      o))))
    (replicate.comp ((fst.comp snd).pair (const false)))

theorem mem_pairs {k n : ℕ} {p : Unary × Unary}
    (h : p ∈ (List.range k).flatMap fun c => (List.range n).map fun e => (unary c, unary e)) :
    ∃ c e, p = (unary c, unary e) := by
  obtain ⟨c, -, he⟩ := List.mem_flatMap.1 h
  obtain ⟨e, -, rfl⟩ := List.mem_map.1 he
  exact ⟨c, e, rfl⟩

/-- **The equality program computes `ldEq`.** -/
theorem ldEqF_eq (k n Na N : ℕ) :
    ldEqF (unary t, unary k, unary n, unary Na, unary N) = eqsCons t ht (ldEq N Na k n) := by
  have hl : ldEq N Na k n = ((List.range k).flatMap fun c => (List.range n).map fun e =>
      (unary c, unary e)).map fun p : Unary × Unary =>
        ((fldAt t ht N ((p.1.length * n + p.2.length) * t) -
          fldAt t ht N (Na + (p.1.length * n + p.2.length) * t) :
          (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier), (0 : Fq t ht)) := by
    simp only [ldEq, List.map_flatMap, List.map_map, Function.comp_def, length_unary]
  rw [hl]
  refine eqsConsF_eq _ _ _ _ _ (t := t) (ht := ht) (N := N) rfl rfl
    (by simp only [comp_apply, pair_apply, fst_apply, snd_apply, pairsF_apply]) _ _ ?_ ?_
  · intro p hp z hz
    obtain ⟨c, e, rfl⟩ := mem_pairs hp
    simp only [comp_apply, pair_apply, fst_apply, snd_apply, ap₂_apply, mulU_apply,
      append_unary, xorBitsProg_apply, windowF_apply, length_unary]
    rw [window_eq_fldAt z hz.le, window_eq_fldAt z hz.le, shoupXorBits_correct,
      LinearMap.sub_apply, CharTwo.sub_eq_add]
  · intro p _
    simp only [comp_apply, pair_apply, fst_apply, snd_apply, replicate_apply, const_apply,
      length_unary, zeros_eq t ht]

/-! ## Line polynomials against point values -/

/-- The input of the line equations: `t`, `k`, the number `n` of coefficients, the offsets `oL`
of the line answer and `oP` of the point answer, `N`, and the parameter's bits. -/
abbrev LineIn : Type := Unary × Unary × Unary × Unary × Unary × Unary × BitStr

/-- **The line equations** `ldLine`, as a program: at `c`, Horner's evaluation at the parameter of
the `n` windows of the `c`-th line polynomial, plus the window of the `c`-th point value. -/
def ldLineF : PolyTimeFun LineIn (List BitStr) :=
  let inp : PolyTimeFun ((Unary × LineIn) × BitStr) LineIn := snd.comp fst
  let tU := fst.comp inp
  let nU := fst.comp (snd.comp (snd.comp inp))
  let oL := fst.comp (snd.comp (snd.comp (snd.comp inp)))
  let oP := fst.comp (snd.comp (snd.comp (snd.comp (snd.comp inp))))
  let α := snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp inp)))))
  let c := fst.comp fst
  -- the window of coefficient `e` of the `c`-th polynomial, with `e` first in the input
  let coefW : PolyTimeFun (Unary × ((Unary × LineIn) × BitStr)) BitStr :=
    windowF.comp ((tU.comp snd).pair ((ap₂ append (oL.comp snd)
      (mulU.comp ((ap₂ append (mulU.comp ((c.comp snd).pair (nU.comp snd))) fst).pair
        (tU.comp snd)))).pair (snd.comp snd)))
  let horner := shoupHornerProg.comp (tU.pair (α.pair (mapR coefW (rangeU.comp nU))))
  let ptW := windowF.comp (tU.pair ((ap₂ append oP (mulU.comp (c.pair tU))).pair snd))
  eqsConsF fst (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
    (rangeU.comp (fst.comp snd)) (xorBitsProg.comp (horner.pair ptW))
    (replicate.comp ((fst.comp snd).pair (const false)))

/-- **The line program computes `ldLine`.** -/
theorem ldLineF_eq (k n oL oP N : ℕ) (α : Fq t ht) :
    ldLineF (unary t, unary k, unary n, unary oL, unary oP, unary N,
      (shoupBinField t ht).toBits α) = eqsCons t ht (ldLine N k n oL oP α) := by
  have hl : ldLine N k n oL oP α = ((List.range k).map unary).map fun c : Unary =>
      ((∑ e ∈ Finset.range n, mulL (α ^ e) ∘ₗ fldAt t ht N (oL + (c.length * n + e) * t) -
        fldAt t ht N (oP + c.length * t) :
          (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier), (0 : Fq t ht)) := by
    simp only [ldLine, List.map_map, Function.comp_def, length_unary]
  rw [hl]
  refine eqsConsF_eq _ _ _ _ _ (t := t) (ht := ht) (N := N) rfl rfl
    (by simp only [comp_apply, fst_apply, snd_apply, rangeU_apply, length_unary]) _ _ ?_ ?_
  · intro c hc z hz
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hc
    have hcoef : (List.range n).map (fun e => window z (oL + (c * n + e) * t) t) =
        (shoupBinField t ht).vecBits
          (fun e : Fin n => fldAt t ht N (oL + (c * n + e) * t) (Intro.bitVec N z)) := by
      simp only [BinField.vecBits]
      apply List.ext_getElem (by simp)
      intro i h1 h2
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rw [window_eq_fldAt z hz.le]
    simp only [comp_apply, pair_apply, fst_apply, snd_apply, ap₂_apply, mulU_apply,
      append_unary, mapR_apply, rangeU_apply, length_unary, xorBitsProg_apply, windowF_apply,
      List.map_map, Function.comp_def]
    rw [hcoef, shoupHornerProg_ofFn t ht, window_eq_fldAt (ht := ht) z hz.le, shoupXorBits_correct,
      LinearMap.sub_apply, CharTwo.sub_eq_add, LinearMap.sum_apply]
    congr 2
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply]
    exact mul_comm _ _
  · intro c _
    simp only [comp_apply, pair_apply, fst_apply, snd_apply, replicate_apply, const_apply,
      length_unary, zeros_eq t ht]

/-! ## The low-degree vector of a question -/

/-- **The low-degree bits of a typed question's vector** are its last `D j * t` bits. -/
theorem ldBitsV_ldPart {j rV : ℕ} (y : Fin (rV + D j * t) → 𝔽₂) :
    ldBitsV j t ht (ldPart t ht j rV y) = (CL.toBits y).drop rV := by
  rw [← toBits_ld j t ht, ldPart, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
    CL.drop_toBits]

/-- **The runs of the low-degree bits** of a typed question: the point, the direction, the
seed. -/
theorem blocks1_ldPart {j rV : ℕ} (y : Fin (rV + D j * t) → 𝔽₂) :
    blocks1 (unary t) (unary (2 ^ j)) ((CL.toBits y).drop rV) =
      ((shoupBinField t ht).vecBits ((regs j).ptOf (ldPart t ht j rV y)),
        (shoupBinField t ht).vecBits ((regs j).dirOf (ldPart t ht j rV y)),
        [(shoupBinField t ht).toBits (ldPart t ht j rV y (regs j).coord)]) := by
  rw [← ldBitsV_ldPart, blocks1_ldBitsV]

/-- The runs of `M + M + 1` blocks of `t` bits, on `(t, M, z)`. -/
def blkF : PolyTimeFun (Unary × Unary × BitStr) Blocks :=
  let m := fst.comp snd
  let l := Introspection.BinaryBlock.splitBlocksProg.comp
    ((ap₂ append m (ap₂ append m (const (unary 1)))).pair (fst.pair (snd.comp snd)))
  (take.comp (l.pair m)).pair ((take.comp ((drop.comp (l.pair m)).pair m)).pair
    (drop.comp ((drop.comp (l.pair m)).pair m)))

theorem blkF_apply (k m : Unary) (z : BitStr) : blkF (k, m, z) = blocks1 k m z := by
  simp only [blkF, blocks1, pair_apply, comp_apply, take_apply, drop_apply, ap₂_apply,
    append_apply, const_apply, fst_apply, snd_apply,
    Introspection.BinaryBlock.splitBlocksProg_apply, List.length_append, length_unary]

/-- The direction `e_i` of an axis-parallel line, on `(t, M, i)`: `M` field elements, one at `i`,
zero elsewhere. -/
def dirAF : PolyTimeFun (Unary × Unary × ℕ) (List BitStr) :=
  let zero : PolyTimeFun (ℕ × (Unary × Unary × ℕ)) BitStr :=
    replicate.comp ((fst.comp snd).pair (const false))
  mapR (ite (ap₂ SAT.ArrayProg.eqNat fst (snd.comp (snd.comp snd))) (oneBitsProg.comp zero) zero)
    (SAT.range'P.comp ((const 0).pair (fst.comp snd)))

theorem dirAF_apply {M : ℕ} (i : Fin M) :
    dirAF (unary t, unary M, (i : ℕ)) =
      (shoupBinField t ht).vecBits (Pi.single i (1 : Fq t ht)) := by
  simp only [dirAF, mapR_apply, comp_apply, pair_apply, const_apply, SAT.range'P_apply,
    length_unary, fst_apply, snd_apply, BinField.vecBits]
  rw [← List.range_eq_range']
  apply List.ext_getElem (by simp)
  intro l h1 h2
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, PolyTimeFun.ite_apply,
    ap₂_apply, SAT.ArrayProg.eqNat_apply, comp_apply, pair_apply, fst_apply, snd_apply,
    replicate_apply, const_apply, length_unary, oneBitsProg_apply]
  by_cases h : l = (i : ℕ)
  · have hl : (⟨l, by simpa using h1⟩ : Fin M) = i := Fin.ext h
    rw [if_pos (decide_eq_true h), hl, Pi.single_eq_same,
      shoupBinField_oneBits t ht _ (by simp)]
  · have hl : (⟨l, by simpa using h1⟩ : Fin M) ≠ i := fun e => h (congrArg Fin.val e)
    rw [if_neg (by simpa using h), Pi.single_eq_of_ne hl, zeros_eq t ht]

/-! ## The checks at two questions of one role -/

/-- The input of the low-degree checks: `t`, `j`, `M`, `d`; the number `k` of codewords, the
length `Na` of the first answer, `N`; the two questions' types and low-degree bits. -/
abbrev LdCIn : Type :=
  (Unary × Unary × Unary × Unary) × (Unary × Unary × Unary) × (LIDT.CL.Ty × BitStr) ×
    (LIDT.CL.Ty × BitStr)

section Branches

def cT : PolyTimeFun LdCIn Unary := fst.comp fst
def cJ : PolyTimeFun LdCIn Unary := fst.comp (snd.comp fst)
def cM : PolyTimeFun LdCIn Unary := fst.comp (snd.comp (snd.comp fst))
def cD : PolyTimeFun LdCIn Unary := snd.comp (snd.comp (snd.comp fst))
def cK : PolyTimeFun LdCIn Unary := fst.comp (fst.comp snd)
def cNa : PolyTimeFun LdCIn Unary := fst.comp (snd.comp (fst.comp snd))
def cN : PolyTimeFun LdCIn Unary := snd.comp (snd.comp (fst.comp snd))
def cS₁ : PolyTimeFun LdCIn LIDT.CL.Ty := fst.comp (fst.comp (snd.comp snd))
def cS₂ : PolyTimeFun LdCIn LIDT.CL.Ty := fst.comp (snd.comp (snd.comp snd))

/-- The runs of a question's low-degree bits. -/
def cBlk (i : Bool) : PolyTimeFun LdCIn Blocks :=
  blkF.comp (cT.pair (cM.pair ((if i then snd.comp (snd.comp (snd.comp snd))
    else snd.comp (fst.comp (snd.comp snd))))))

/-- A question's point. -/
def cPt (i : Bool) : PolyTimeFun LdCIn (List BitStr) := fst.comp (cBlk i)
/-- A question's raw direction. -/
def cDir (i : Bool) : PolyTimeFun LdCIn (List BitStr) := fst.comp (snd.comp (cBlk i))
/-- The selected direction of a question's axis-parallel line. -/
def cDirA (i : Bool) : PolyTimeFun LdCIn (List BitStr) :=
  dirAF.comp (cT.pair (cM.pair (Introspection.SeedProgram.selectorProg.comp (cT.pair
    (cJ.pair ((headD []).comp (snd.comp (snd.comp (cBlk i)))))))))

/-- The equality equations of `n` coefficients. -/
def eqB (n : PolyTimeFun LdCIn Unary) : PolyTimeFun LdCIn (List BitStr) :=
  ldEqF.comp (cT.pair (cK.pair (n.pair (cNa.pair cN))))

/-- The guard and the line equations of `n` coefficients, the line question `i` with direction
`dir i` against the point question `!i`. -/
def lineB (i : Bool) (dir : Bool → PolyTimeFun LdCIn (List BitStr))
    (n : PolyTimeFun LdCIn Unary) : PolyTimeFun LdCIn (List BitStr) :=
  let line := cT.pair ((cPt i).pair ((dir i).pair (cPt !i)))
  let oL := if i then cNa else const (unary 0)
  let oP := if i then const (unary 0) else cNa
  ap₂ append (guardConsF.comp ((memberProg.comp line).pair cN))
    (ldLineF.comp (cT.pair (cK.pair (n.pair (oL.pair (oP.pair (cN.pair
      (parameterProg.comp line))))))))

/-- The number of coefficients of an axis-parallel line polynomial, `d + 1`. -/
def ncA : PolyTimeFun LdCIn Unary := ap₂ append cD (const (unary 1))
/-- The number of coefficients of a diagonal line polynomial, `M d + 1`. -/
def ncD : PolyTimeFun LdCIn Unary := ap₂ append (mulU.comp (cM.pair cD)) (const (unary 1))

/-- The branch at a pair of types. -/
def ldBranch : LIDT.CL.Ty × LIDT.CL.Ty → PolyTimeFun LdCIn (List BitStr)
  | (.point, .point) => eqB (const (unary 1))
  | (.aline, .aline) => eqB ncA
  | (.dline, .dline) => eqB ncD
  | (.aline, .point) => lineB false cDirA ncA
  | (.point, .aline) => lineB true cDirA ncA
  | (.dline, .point) => lineB false cDir ncD
  | (.point, .dline) => lineB true cDir ncD
  | _ => const []

end Branches

/-- **The low-degree checks**, as a program, by the pair of types. -/
def ldConsF : PolyTimeFun LdCIn (List BitStr) := choose (cS₁.pair cS₂) ldBranch (const [])

section Correct

variable {j d : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
  (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM)
  (hsel : ∀ a, ((sel.χ a : Fin (2 ^ j)) : ℕ) =
    Introspection.SeedProgram.selectorProg (unary t, unary j, (shoupBinField t ht).toBits a))
  {rV : ℕ} (k Na N : ℕ) (S₁ S₂ : LIDT.CL.Ty) (y₁ y₂ : Fin (rV + D j * t) → 𝔽₂)

/-- The input at two typed questions. -/
abbrev ldIn : LdCIn :=
  ((unary t, unary j, unary (2 ^ j), unary d), (unary k, unary Na, unary N),
    (S₁, (CL.toBits y₁).drop rV), (S₂, (CL.toBits y₂).drop rV))

include hsel in
theorem cDirA_eq (i : Bool) :
    cDirA i (ldIn (t := t) (j := j) (d := d) k Na N S₁ S₂ y₁ y₂) =
      (shoupBinField t ht).vecBits (Pi.single (LIDT.CL.chi hM
        (sel.π (ldPart t ht j rV (if i then y₂ else y₁) (regs j).coord))) (1 : Fq t ht)) := by
  rw [sel.chi_π]
  have e : cDirA i (ldIn (t := t) (j := j) (d := d) k Na N S₁ S₂ y₁ y₂) =
      dirAF (unary t, unary (2 ^ j),
        ((sel.χ (ldPart t ht j rV (if i then y₂ else y₁) (regs j).coord) : Fin (2 ^ j)) : ℕ)) := by
    rw [hsel]
    cases i <;> simp only [cDirA, cBlk, comp_apply, pair_apply, cT, cM, cJ, fst_apply, snd_apply,
      Bool.false_eq_true, ite_false, ite_true, blkF_apply, blocks1_ldPart (ht := ht),
      headD_apply, List.headD_cons]
  rw [e]
  exact dirAF_apply _

theorem cPt_eq (i : Bool) :
    cPt i (ldIn (t := t) (j := j) (d := d) k Na N S₁ S₂ y₁ y₂) =
      (shoupBinField t ht).vecBits ((regs j).ptOf (ldPart t ht j rV (if i then y₂ else y₁))) := by
  cases i <;> simp only [cPt, cBlk, comp_apply, pair_apply, cT, cM, fst_apply, snd_apply,
    Bool.false_eq_true, ite_false, ite_true, blkF_apply, blocks1_ldPart (ht := ht)]

theorem cDir_eq (i : Bool) :
    cDir i (ldIn (t := t) (j := j) (d := d) k Na N S₁ S₂ y₁ y₂) =
      (shoupBinField t ht).vecBits ((regs j).dirOf (ldPart t ht j rV (if i then y₂ else y₁))) := by
  cases i <;> simp only [cDir, cBlk, comp_apply, pair_apply, cT, cM, fst_apply, snd_apply,
    Bool.false_eq_true, ite_false, ite_true, blkF_apply, blocks1_ldPart (ht := ht)]

theorem memberProg_eq (origin direction point : Fin (2 ^ j) → Fq t ht) :
    memberProg (unary t, (shoupBinField t ht).vecBits origin,
      (shoupBinField t ht).vecBits direction, (shoupBinField t ht).vecBits point) =
      decide (∃ τ : Fq t ht, point = origin + τ • direction) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  exact memberProg_correct t ht origin direction point

theorem parameter_eq_lineParam (origin direction point : Fin (2 ^ j) → Fq t ht) :
    parameter origin direction point = LIDT.CL.lineParam origin direction point := by
  rw [parameter_eq]
  rfl

include hsel in
/-- **The low-degree program computes the low-degree checks** at two typed questions. -/
theorem ldConsF_eq :
    ldConsF (ldIn (t := t) (j := j) (d := d) k Na N S₁ S₂ y₁ y₂) =
      ldCons j d hM k Na N (ldQ t ht j rV sel S₁ y₁) (ldQ t ht j rV sel S₂ y₂) := by
  have hS : (cS₁.pair cS₂) (ldIn (t := t) (j := j) (d := d) k Na N S₁ S₂ y₁ y₂) = (S₁, S₂) :=
    rfl
  have hA := cDirA_eq (d := d) sel hsel k Na N S₁ S₂ y₁ y₂
  have hP := cPt_eq (ht := ht) (d := d) k Na N S₁ S₂ y₁ y₂
  have hD := cDir_eq (ht := ht) (d := d) k Na N S₁ S₂ y₁ y₂
  rw [ldConsF, choose_apply, hS]
  cases S₁ <;> cases S₂ <;>
    simp only [ldBranch, ldQ, LIDT.CL.Regs.questionOf, ldCons, eqB, lineB, ncA, ncD, comp_apply,
      pair_apply, ap₂_apply, const_apply, cT, cK, cNa, cN, cM, cD, fst_apply, snd_apply,
      mulU_apply, append_unary, ldEqF_eq (ht := ht), Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ite_false, ite_true, hA, hP, hD, memberProg_eq, parameterProg_correct,
      parameter_eq_lineParam, ldLineF_eq, guardConsF_apply, length_unary] <;>
    simp only [append_apply]

end Correct

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.ArLpSlots -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The consistency and indifference checks, as programs

Slice P4h of `planning/aldous-lyons-track.md`: the constraints of the consistency checks
(`Typed.consCons`) and of the indifference checks (`Typed.indCons`) of the answer-reduced game,
computed by programs from the parameters and the layout of the answers.

* `copyF`: the equations that listed codewords of one answer are listed codewords of the other
  (`copyF_eq`); `consConsF` lists the isolated player's two codewords against the oracle's
  in the same slots, at the positions `idxO` (`consConsF_eq`).
* `indF`: the equations that the coefficients `1, …, d` of the codewords whose blocks miss a
  direction vanish (`indF_eq`), the blocks read off a table of intervals of wires (`ivF`, the
  blocks of `MIPRE.Tailored.AnsRed.Slot.lo`); `indConsF` at an axis-parallel line, in the
  direction its seed selects (`indConsF_eq`).
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.LowDegree.BinaryPolynomial
  MIPRE.Tailored.Intro MIPRE.AnswerReduction.StageProg

variable {t : ℕ} {ht : 1 ≤ t}

/-! ## Copies of codewords -/

/-- The input of the copy equations: `t`, the number `n` of coefficients, the offsets `oI` and
`oO` of the two answers, `N`, and the copied codewords `(c, o_c)`: the `c`-th codeword of the
first answer is the `o_c`-th of the second. -/
abbrev CopyIn : Type := Unary × Unary × Unary × Unary × Unary × List (Unary × Unary)

/-- **The copy equations**, as a program: at `((c, o_c), e)`, the window of coefficient `e` of the
`c`-th codeword at `oI` plus that of the `o_c`-th at `oO`. -/
def copyF : PolyTimeFun CopyIn (List BitStr) :=
  let inp : PolyTimeFun ((((Unary × Unary) × Unary) × CopyIn) × BitStr) CopyIn := snd.comp fst
  let tU := fst.comp inp
  let nU := fst.comp (snd.comp inp)
  let c := fst.comp (fst.comp (fst.comp fst))
  let oc := snd.comp (fst.comp (fst.comp fst))
  let e := snd.comp (fst.comp fst)
  let off (o : PolyTimeFun ((((Unary × Unary) × Unary) × CopyIn) × BitStr) Unary)
      (i : PolyTimeFun ((((Unary × Unary) × Unary) × CopyIn) × BitStr) Unary) :=
    ap₂ append o (mulU.comp ((ap₂ append (mulU.comp (i.pair nU)) e).pair tU))
  let w (o : PolyTimeFun ((((Unary × Unary) × Unary) × CopyIn) × BitStr) Unary) :=
    windowF.comp (tU.pair (o.pair snd))
  eqsConsF fst (fst.comp (snd.comp (snd.comp (snd.comp snd))))
    (flatMapR (mapR ((fst.comp snd).pair fst) (rangeU.comp (fst.comp (snd.comp snd))))
      (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
    (xorBitsProg.comp ((w (off (fst.comp (snd.comp (snd.comp inp))) c)).pair
      (w (off (fst.comp (snd.comp (snd.comp (snd.comp inp)))) oc))))
    (replicate.comp ((fst.comp snd).pair (const false)))

/-- **The copy program computes the copy equations.** -/
theorem copyF_eq (n oI oO N : ℕ) (cws : List (ℕ × ℕ)) :
    copyF (unary t, unary n, unary oI, unary oO, unary N, cws.map fun p => (unary p.1, unary p.2)) =
      eqsCons t ht (cws.flatMap fun p => (List.range n).map fun e =>
        (fldAt t ht N (oI + (p.1 * n + e) * t) - fldAt t ht N (oO + (p.2 * n + e) * t),
          (0 : Fq t ht))) := by
  have hl : (cws.flatMap fun p => (List.range n).map fun e =>
      ((fldAt t ht N (oI + (p.1 * n + e) * t) - fldAt t ht N (oO + (p.2 * n + e) * t) :
        (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier), (0 : Fq t ht))) =
      ((cws.map fun p => (unary p.1, unary p.2)).flatMap fun p => (List.range n).map fun e =>
        (p, unary e)).map fun q : (Unary × Unary) × Unary =>
          ((fldAt t ht N (oI + (q.1.1.length * n + q.2.length) * t) -
            fldAt t ht N (oO + (q.1.2.length * n + q.2.length) * t) :
              (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier), (0 : Fq t ht)) := by
    simp only [List.map_flatMap, List.flatMap_map, List.map_map, Function.comp_def, length_unary]
  rw [hl]
  refine eqsConsF_eq _ _ _ _ _ (t := t) (ht := ht) (N := N) rfl rfl ?_ _ _ ?_ ?_
  · simp only [flatMapR_apply, mapR_apply, comp_apply, fst_apply, snd_apply, pair_apply,
      rangeU_apply, length_unary, List.map_map, Function.comp_def]
  · intro q hq z hz
    obtain ⟨p, hp, hq'⟩ := List.mem_flatMap.1 hq
    obtain ⟨⟨a, b⟩, -, rfl⟩ := List.mem_map.1 hp
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hq'
    simp only [comp_apply, pair_apply, fst_apply, snd_apply, ap₂_apply, mulU_apply, append_unary,
      xorBitsProg_apply, windowF_apply, length_unary]
    rw [window_eq_fldAt (ht := ht) z hz.le, window_eq_fldAt (ht := ht) z hz.le,
      shoupXorBits_correct, LinearMap.sub_apply, CharTwo.sub_eq_add]
  · intro q _
    simp only [comp_apply, pair_apply, fst_apply, snd_apply, replicate_apply, const_apply,
      length_unary, zeros_eq t ht]

/-! ## The consistency checks -/

section ConsCons

variable {L : PcpDims}

/-- **An isolated player's copy equations**: its two codewords against the oracle's in the same
slots, `g_A, g_{La}` at the oracle's positions `0` and `R` for Alice, `g_B, g_{Lb}` at `1` and
`R + 1` for Bob, `R` the oracle's readable count. -/
theorem consEqs_alice (N oI oO n : ℕ) : consEqs (t := t) (ht := ht) L N oI oO n .alice =
    [(0, 0), (1, (rSlots L).length)].flatMap fun p => (List.range n).map fun e =>
      (fldAt t ht N (oI + (p.1 * n + e) * t) - fldAt t ht N (oO + (p.2 * n + e) * t),
        (0 : Fq t ht)) := by
  simp [consEqs, slotsOf_alice, List.finRange_succ, idxO_gLa]

theorem consEqs_bob (N oI oO n : ℕ) : consEqs (t := t) (ht := ht) L N oI oO n .bob =
    [(0, 1), (1, (rSlots L).length + 1)].flatMap fun p => (List.range n).map fun e =>
      (fldAt t ht N (oI + (p.1 * n + e) * t) - fldAt t ht N (oO + (p.2 * n + e) * t),
        (0 : Fq t ht)) := by
  simp [consEqs, slotsOf_bob, List.finRange_succ, idxO_gLb]

end ConsCons

/-- The input of the consistency checks: `t`, the number `n` of coefficients, `Na`, `N`, the
oracle's readable count `R`, and the two roles. -/
abbrev ConsIn : Type := Unary × Unary × Unary × Unary × Unary × (Role × Role)

section ConsBranch

def kT : PolyTimeFun ConsIn Unary := fst
def kN : PolyTimeFun ConsIn Unary := fst.comp snd
def kNa : PolyTimeFun ConsIn Unary := fst.comp (snd.comp snd)
def kNN : PolyTimeFun ConsIn Unary := fst.comp (snd.comp (snd.comp snd))
def kR : PolyTimeFun ConsIn Unary := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def kRoles : PolyTimeFun ConsIn (Role × Role) := snd.comp (snd.comp (snd.comp (snd.comp snd)))

/-- The copied codewords `(0, i₀), (1, R + i₀)`. -/
def cwsF (i₀ : ℕ) : PolyTimeFun ConsIn (List (Unary × Unary)) :=
  PolyTimeFun.cons ((const (unary 0)).pair (const (unary i₀)))
    (PolyTimeFun.cons ((const (unary 1)).pair (ap₂ append kR (const (unary i₀)))) (const []))

/-- The copy equations at offsets `oI`, `oO`. -/
def copyB (oI oO : PolyTimeFun ConsIn Unary) (i₀ : ℕ) : PolyTimeFun ConsIn (List BitStr) :=
  copyF.comp (kT.pair (kN.pair (oI.pair (oO.pair (kNN.pair (cwsF i₀))))))

/-- The branch at a pair of roles. -/
def consBranch : Role × Role → PolyTimeFun ConsIn (List BitStr)
  | (.alice, .oracle) => copyB (const (unary 0)) kNa 0
  | (.bob, .oracle) => copyB (const (unary 0)) kNa 1
  | (.oracle, .alice) => copyB kNa (const (unary 0)) 0
  | (.oracle, .bob) => copyB kNa (const (unary 0)) 1
  | _ => const []

end ConsBranch

/-- **The consistency checks**, as a program, by the pair of roles. -/
def consConsF : PolyTimeFun ConsIn (List BitStr) := choose kRoles consBranch (const [])

/-- **The consistency program computes the consistency checks.** -/
theorem consConsF_eq (j d : ℕ) (L : PcpDims) (Na N : ℕ) (S : LIDT.CL.Ty) (r₁ r₂ : Role) :
    consConsF (unary t, unary (ncoef j d S), unary Na, unary N, unary (rSlots L).length,
      (r₁, r₂)) = consCons t ht j d L Na N S r₁ r₂ := by
  have hcws : ∀ i₀ : ℕ, cwsF i₀ (unary t, unary (ncoef j d S), unary Na, unary N,
      unary (rSlots L).length, (r₁, r₂)) =
      [(0, i₀), (1, (rSlots L).length + i₀)].map fun p => (unary p.1, unary p.2) := by
    intro i₀
    simp [cwsF, kR, unary_append_unary]
  rw [consConsF, choose_apply]
  cases r₁ <;> cases r₂ <;>
    simp only [kRoles, comp_apply, snd_apply, consBranch, copyB, pair_apply, kT, kN, kNa, kNN,
      fst_apply, const_apply, hcws, copyF_eq (ht := ht), consCons, consEqs_alice, consEqs_bob,
      Nat.add_zero]

/-! ## The indifference checks -/

/-- The input of the indifference equations: `t`, `d`, the offset `o` of the answer, `N`, the
direction `i`, and the blocks of the answer's codewords, as intervals `(lo, len)` of wires. -/
abbrev IndIn : Type := Unary × Unary × Unary × Unary × ℕ × List (Unary × Unary)

/-- **The indifference equations**, as a program: for each codeword whose block misses the
direction, the windows of its coefficients `1, …, d`. -/
def indF : PolyTimeFun IndIn (List BitStr) :=
  let ivs : PolyTimeFun IndIn (List (Unary × Unary)) :=
    snd.comp (snd.comp (snd.comp (snd.comp snd)))
  let el : PolyTimeFun ((Unary × (Unary × Unary)) × IndIn) (Unary × (Unary × Unary)) := fst
  let loN := PolyTimeFun.addUnary.comp ((const 0).pair (fst.comp (snd.comp el)))
  let hiN := PolyTimeFun.addUnary.comp (loN.pair (snd.comp (snd.comp el)))
  let iN : PolyTimeFun ((Unary × (Unary × Unary)) × IndIn) ℕ :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  let inB := ite (ap₂ PolyTimeFun.leNat loN iN)
    (ite (ap₂ PolyTimeFun.leNat hiN iN) (const false) (const true)) (const false)
  let br := ite inB (const [])
    (mapR ((fst.comp (fst.comp snd)).pair fst) (rangeU.comp (fst.comp (snd.comp snd))))
  let idx := flatMapR br (zip.comp ((rangeU.comp (length.comp ivs)).pair ivs))
  let inp : PolyTimeFun (((Unary × Unary) × IndIn) × BitStr) IndIn := snd.comp fst
  let tU := fst.comp inp
  let off := ap₂ append (fst.comp (snd.comp (snd.comp inp))) (mulU.comp ((ap₂ append
    (mulU.comp ((fst.comp (fst.comp fst)).pair (ap₂ append (fst.comp (snd.comp inp))
      (const (unary 1))))) (ap₂ append (snd.comp (fst.comp fst)) (const (unary 1)))).pair tU))
  eqsConsF fst (fst.comp (snd.comp (snd.comp snd))) idx
    (windowF.comp (tU.pair (off.pair snd))) (replicate.comp ((fst.comp snd).pair (const false)))

/-- **The indifference program computes the indifference equations** of codewords with the
given blocks. -/
theorem indF_eq (d o N i : ℕ) (ivs : List (ℕ × ℕ)) :
    indF (unary t, unary d, unary o, unary N, i, ivs.map fun p => (unary p.1, unary p.2)) =
      eqsCons t ht (((List.range ivs.length).zip ivs).flatMap fun p =>
        if p.2.1 ≤ i ∧ i < p.2.1 + p.2.2 then [] else (List.range d).map fun e =>
          ((fldAt t ht N (o + (p.1 * (d + 1) + (e + 1)) * t) :
            (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier), (0 : Fq t ht))) := by
  set is := ((List.range ivs.length).zip ivs).flatMap fun p =>
    if p.2.1 ≤ i ∧ i < p.2.1 + p.2.2 then ([] : List (Unary × Unary))
    else (List.range d).map fun e => (unary p.1, unary e) with his
  have hl : (((List.range ivs.length).zip ivs).flatMap fun p =>
      if p.2.1 ≤ i ∧ i < p.2.1 + p.2.2 then [] else (List.range d).map fun e =>
        ((fldAt t ht N (o + (p.1 * (d + 1) + (e + 1)) * t) :
          (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier), (0 : Fq t ht))) =
      is.map fun q => ((fldAt t ht N (o + (q.1.length * (d + 1) + (q.2.length + 1)) * t) :
        (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier), (0 : Fq t ht)) := by
    simp only [his, List.map_flatMap]
    refine List.flatMap_congr fun p _ => ?_
    split_ifs <;> simp [length_unary]
  rw [hl]
  refine eqsConsF_eq _ _ _ _ _ (t := t) (ht := ht) (N := N) rfl rfl ?_ _ _ ?_ ?_
  · simp only [flatMapR_apply, comp_apply, pair_apply, snd_apply, zip_apply,
      rangeU_apply, length_apply, length_unary, List.length_map, his]
    rw [← List.map_id (List.range ivs.length), List.zip_map, List.map_id, List.flatMap_map]
    refine List.flatMap_congr fun p _ => ?_
    simp only [PolyTimeFun.ite_apply, ap₂_apply, comp_apply, pair_apply, fst_apply, snd_apply,
      const_apply, PolyTimeFun.addUnary_apply, PolyTimeFun.leNat_apply, length_unary,
      Nat.zero_add, mapR_apply, rangeU_apply, List.map_map, Function.comp_def]
    by_cases h₁ : p.2.1 ≤ i <;> by_cases h₂ : p.2.1 + p.2.2 ≤ i <;> simp [h₁, h₂]
  · intro q hq z hz
    obtain ⟨p, -, hq'⟩ := List.mem_flatMap.1 hq
    split_ifs at hq' with hp
    · simp at hq'
    · obtain ⟨e, -, rfl⟩ := List.mem_map.1 hq'
      simp only [comp_apply, pair_apply, fst_apply, snd_apply, ap₂_apply, const_apply,
        mulU_apply, append_unary, windowF_apply, length_unary]
      rw [window_eq_fldAt (ht := ht) z hz.le]
  · intro q _
    simp only [comp_apply, pair_apply, fst_apply, snd_apply, replicate_apply, const_apply,
      length_unary, zeros_eq t ht]

/-! ## The blocks of the codewords -/

section Blocks

variable {j : ℕ} {L : PcpDims}

/-- **A direction lies in a slot's block exactly when it lies in its interval of wires.** -/
theorem mem_blockM_iff (hLM : L.m ≤ 2 ^ j) (s : Slot L) (i : Fin (2 ^ j)) :
    i ∈ blockM j hLM s ↔ s.lo ≤ (i : ℕ) ∧ (i : ℕ) < s.lo + s.size := by
  rw [← Slot.exists_emb_iff]
  simp only [blockM, Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply,
    Fin.ext_iff, Fin.val_castLE]

theorem flatMap_finRange_get {α β : Type*} (l : List α) (f : ℕ → α → List β) :
    (List.finRange l.length).flatMap (fun c : Fin l.length => f c (l.get c)) =
      ((List.range l.length).zip l).flatMap (fun p => f p.1 p.2) := by
  have h : (List.finRange l.length).map (fun c : Fin l.length => ((c : ℕ), l.get c)) =
      (List.range l.length).zip l := by
    apply List.ext_getElem (by simp)
    intro n h1 h2
    simp
  rw [← h, List.flatMap_map]

/-- The blocks of a role's codewords, as intervals of wires. -/
def ivsOf (L : PcpDims) (r : Role) : List (ℕ × ℕ) := (slotsOf L r).map fun s => (s.lo, s.size)

theorem length_ivsOf (r : Role) : (ivsOf L r).length = (slotsOf L r).length := by
  simp [ivsOf]

/-- **The indifference equations are those of the codewords' blocks.** -/
theorem indEqs_eq (d : ℕ) (hLM : L.m ≤ 2 ^ j) (N o : ℕ) (r : Role) (i : Fin (2 ^ j)) :
    indEqs (t := t) (ht := ht) d L hLM N o r i =
      ((List.range (ivsOf L r).length).zip (ivsOf L r)).flatMap fun p =>
        if p.2.1 ≤ (i : ℕ) ∧ (i : ℕ) < p.2.1 + p.2.2 then [] else (List.range d).map fun e =>
          ((fldAt t ht N (o + (p.1 * (d + 1) + (e + 1)) * t) :
            (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier), (0 : Fq t ht)) := by
  have h := flatMap_finRange_get (slotsOf L r) (fun c (s : Slot L) =>
    if s.lo ≤ (i : ℕ) ∧ (i : ℕ) < s.lo + s.size then [] else (List.range d).map fun e =>
      ((fldAt t ht N (o + (c * (d + 1) + (e + 1)) * t) :
        (Fin N → ZMod 2) →ₗ[ZMod 2] (shoupBinField t ht).carrier), (0 : Fq t ht)))
  simp only [indEqs, mem_blockM_iff] at h ⊢
  rw [h, length_ivsOf, ivsOf, ← List.map_id (List.range (slotsOf L r).length), List.zip_map,
    List.map_id, List.flatMap_map]
  rfl

theorem ivsOf_alice : ivsOf L .alice = [(1, L.ℓ), (L.ℓ + L.ℓ + 3, L.ℓ)] := rfl
theorem ivsOf_bob : ivsOf L .bob = [(L.ℓ + 2, L.ℓ), (L.ℓ + L.ℓ + 3 + L.ℓ, L.ℓ)] := rfl

variable (L) in
/-- **The oracle's blocks, in runs**: `(count, lo, len)`, in the order of its codewords. -/
def oracleRuns : List (ℕ × ℕ × ℕ) :=
  let vO := L.ℓ + L.ℓ + 3
  let vW (k : ℕ) := L.ℓ + L.ℓ + 3 + L.oW + k * L.r
  let oL (k : ℕ) := L.ℓ + L.ℓ + 3 + L.ℓ + L.ℓ + k * L.dm
  [(1, 1, L.ℓ), (1, L.ℓ + 2, L.ℓ), (1, vO, L.oW), (1, vW 0, L.r), (1, vW 1, L.r), (1, vW 2, L.r),
    (L.m, 0, L.m), (L.ℓ, 1, L.ℓ), (L.ℓ, L.ℓ + 2, L.ℓ), (L.oW, vO, L.oW), (L.r, vW 0, L.r),
    (L.r, vW 1, L.r), (L.r, vW 2, L.r), (1, vO, L.ℓ), (1, vO + L.ℓ, L.ℓ), (1, oL 0, L.dm),
    (1, oL 1, L.dm), (1, oL 2, L.dm), (L.oW, vO, L.oW), (L.ℓ, vO, L.ℓ), (L.ℓ, vO + L.ℓ, L.ℓ),
    (L.dm, oL 0, L.dm), (L.dm, oL 1, L.dm), (L.dm, oL 2, L.dm)]

/-- **The oracle's blocks are its runs, expanded.** -/
theorem ivsOf_oracle :
    ivsOf L .oracle = (oracleRuns L).flatMap fun r => List.replicate r.1 (r.2.1, r.2.2) := by
  simp [ivsOf, oracleRuns, slotsOf, rOf, lOf, rSlots, lSlots, List.map_ofFn, Function.comp_def,
    Slot.lo, Slot.size, finRange3_flatMap, List.ofFn_const, List.ofFn_succ, List.append_assoc]

end Blocks

/-! ## The tables, as programs -/

/-- A list of programs, as a program of lists. -/
def listF {α β : Type} [SizedEncoding α] [SizedEncoding β] :
    List (PolyTimeFun α β) → PolyTimeFun α (List β)
  | [] => const []
  | f :: fs => PolyTimeFun.cons f (listF fs)

@[simp] theorem listF_apply {α β : Type} [SizedEncoding α] [SizedEncoding β]
    (fs : List (PolyTimeFun α β)) (a : α) : listF fs a = fs.map fun f => f a := by
  induction fs with
  | nil => rfl
  | cons f fs ih => simp [listF, ih]

section Tables

/-- A constant in unary. -/
abbrev uC (c : ℕ) : PolyTimeFun ArParams Unary := const (unary c)
/-- `◇' = 2ℓ + 3◇ + 6`, the width of an index of `O`. -/
def oWF : PolyTimeFun ArParams Unary :=
  ap₂ append (ap₂ append (ap₂ append pL pL) ((AnswerReduction.ParRoutine.timesU 3).comp pDm)) (uC 6)
/-- `m`, the number of wires. -/
def mF : PolyTimeFun ArParams Unary :=
  ap₂ append (ap₂ append (ap₂ append (ap₂ append (ap₂ append (ap₂ append pL (uC 1))
    (ap₂ append pL (uC 1))) (ap₂ append oWF (uC 1)))
    ((AnswerReduction.ParRoutine.timesU 3).comp pR)) (uC 6)) pS
/-- The first wire of an index of `O`, `2ℓ + 3`. -/
def vOF : PolyTimeFun ArParams Unary := ap₂ append (ap₂ append pL pL) (uC 3)
/-- The first wire of the `k`-th witness index. -/
def vWF (k : ℕ) : PolyTimeFun ArParams Unary :=
  ap₂ append (ap₂ append vOF oWF) ((AnswerReduction.ParRoutine.timesU k).comp pR)
/-- The first wire of the `k`-th copy's cell. -/
def oLF (k : ℕ) : PolyTimeFun ArParams Unary :=
  ap₂ append (ap₂ append (ap₂ append vOF pL) pL) ((AnswerReduction.ParRoutine.timesU k).comp pDm)

/-- A run `(count, lo, len)`. -/
abbrev trF (c lo len : PolyTimeFun ArParams Unary) : PolyTimeFun ArParams (Unary × Unary × Unary) :=
  c.pair (lo.pair len)

/-- **The oracle's runs of blocks**, as a program of the parameters. -/
def runsF : PolyTimeFun ArParams (List (Unary × Unary × Unary)) :=
  listF [trF (uC 1) (uC 1) pL, trF (uC 1) (ap₂ append pL (uC 2)) pL, trF (uC 1) vOF oWF,
    trF (uC 1) (vWF 0) pR, trF (uC 1) (vWF 1) pR, trF (uC 1) (vWF 2) pR, trF mF (uC 0) mF,
    trF pL (uC 1) pL, trF pL (ap₂ append pL (uC 2)) pL, trF oWF vOF oWF, trF pR (vWF 0) pR,
    trF pR (vWF 1) pR, trF pR (vWF 2) pR, trF (uC 1) vOF pL, trF (uC 1) (ap₂ append vOF pL) pL,
    trF (uC 1) (oLF 0) pDm, trF (uC 1) (oLF 1) pDm, trF (uC 1) (oLF 2) pDm, trF oWF vOF oWF,
    trF pL vOF pL, trF pL (ap₂ append vOF pL) pL, trF pDm (oLF 0) pDm, trF pDm (oLF 1) pDm,
    trF pDm (oLF 2) pDm]

theorem runsF_arParams (t j d : ℕ) (L : PcpDims) (e : Data) :
    runsF (arParams t j d L e) =
      (oracleRuns L).map fun r => (unary r.1, unary r.2.1, unary r.2.2) := by
  simp only [runsF, listF_apply, List.map_cons, List.map_nil, oracleRuns, trF, pair_apply,
    ap₂_apply, comp_apply, const_apply, oWF, mF, vOF, vWF, oLF, append_unary,
    AnswerReduction.ParRoutine.timesU_apply, pL_arParams, pDm_arParams, pR_arParams,
    pS_arParams, length_unary, PcpDims.oW, PcpDims.m, PcpDims.nIn]

/-- The blocks of a role's codewords, at a role. -/
def ivBranch : Role → PolyTimeFun (ArParams × Role) (List (Unary × Unary))
  | .alice => listF [((uC 1).pair pL).comp fst, (vOF.pair pL).comp fst]
  | .bob => listF [((ap₂ append pL (uC 2)).pair pL).comp fst,
      ((ap₂ append vOF pL).pair pL).comp fst]
  | .oracle => flatMapR (replicate.comp ((fst.comp fst).pair (snd.comp fst))) (runsF.comp fst)

/-- **The blocks of a role's codewords**, as a program. -/
def ivF : PolyTimeFun (ArParams × Role) (List (Unary × Unary)) := choose snd ivBranch (const [])

theorem ivF_eq (t j d : ℕ) (L : PcpDims) (e : Data) (r : Role) :
    ivF (arParams t j d L e, r) = (ivsOf L r).map fun p => (unary p.1, unary p.2) := by
  rw [ivF, choose_apply, snd_apply]
  cases r
  · simp only [ivBranch, flatMapR_apply, comp_apply, fst_apply, runsF_arParams, ivsOf_oracle,
      List.flatMap_map, List.map_flatMap]
    refine List.flatMap_congr fun q _ => ?_
    simp [replicate_apply, length_unary, List.map_replicate]
  · simp only [ivBranch, listF_apply, List.map_cons, List.map_nil, comp_apply, fst_apply,
      pair_apply, const_apply, ap₂_apply, vOF, append_unary, pL_arParams, ivsOf_alice]
  · simp only [ivBranch, listF_apply, List.map_cons, List.map_nil, comp_apply, fst_apply,
      pair_apply, const_apply, ap₂_apply, vOF, append_unary, pL_arParams, ivsOf_bob]

end Tables

/-! ## The indifference checks at a question -/

/-- The input of the indifference checks of one answer: the parameters, the answer's offset `o`,
`N`, its type, and its question's low-degree bits. -/
abbrev IndCIn : Type := ArParams × Unary × Unary × (Role × LIDT.CL.Ty) × BitStr

section IndBranch

def iP : PolyTimeFun IndCIn ArParams := fst
def iO : PolyTimeFun IndCIn Unary := fst.comp snd
def iN : PolyTimeFun IndCIn Unary := fst.comp (snd.comp snd)
def iTy : PolyTimeFun IndCIn (Role × LIDT.CL.Ty) := fst.comp (snd.comp (snd.comp snd))
def iB : PolyTimeFun IndCIn BitStr := snd.comp (snd.comp (snd.comp snd))

/-- The direction the question's seed selects. -/
def iChi : PolyTimeFun IndCIn ℕ :=
  Introspection.SeedProgram.selectorProg.comp ((pT.comp iP).pair ((pJ.comp iP).pair
    ((headD []).comp (snd.comp (snd.comp (blkF.comp ((pT.comp iP).pair ((pM.comp iP).pair
      iB))))))))

/-- The indifference equations of an axis-parallel line answer. -/
def indAline : PolyTimeFun IndCIn (List BitStr) :=
  indF.comp ((pT.comp iP).pair ((pD.comp iP).pair (iO.pair (iN.pair (iChi.pair
    (ivF.comp (iP.pair (fst.comp iTy))))))))

/-- The branch at a type of the low-degree test. -/
def indBranch : LIDT.CL.Ty → PolyTimeFun IndCIn (List BitStr)
  | .aline => indAline
  | _ => const []

end IndBranch

/-- **The indifference checks of an answer**, as a program, by its type. -/
def indConsF : PolyTimeFun IndCIn (List BitStr) := choose (snd.comp iTy) indBranch (const [])

/-- **The indifference program computes the indifference checks** of an answer. -/
theorem indConsF_eq {j : ℕ} {hM : 2 ^ j ∣ Fintype.card (Fq t ht)}
    (sel : LIDT.CL.Sel (Fq t ht) (2 ^ j) hM)
    (hsel : ∀ a, ((sel.χ a : Fin (2 ^ j)) : ℕ) =
      Introspection.SeedProgram.selectorProg (unary t, unary j, (shoupBinField t ht).toBits a))
    {rV : ℕ} {L : PcpDims} (hLM : L.m ≤ 2 ^ j) (d o N : ℕ) (e : Data) (r : Role)
    (S : LIDT.CL.Ty) (y : Fin (rV + D j * t) → 𝔽₂) :
    indConsF (arParams t j d L e, unary o, unary N, (r, S), (CL.toBits y).drop rV) =
      indCons j d L hM hLM N o r (ldQ t ht j rV sel S y) := by
  rw [indConsF, choose_apply]
  cases S
  · rfl
  · simp only [iTy, comp_apply, fst_apply, snd_apply, indBranch, ldQ, LIDT.CL.Regs.questionOf,
      indCons, sel.chi_π, indAline, pair_apply, iP, iO, iN, iChi, iB, pT_arParams,
      pD_arParams, pJ_arParams, pM_arParams, blkF_apply, blocks1_ldPart (ht := ht), headD_apply,
      List.headD_cons, ← hsel, ivF_eq, indF_eq (ht := ht), indEqs_eq]
  · rfl

end MIPRE.Tailored.AnsRed.Typed

end
end


