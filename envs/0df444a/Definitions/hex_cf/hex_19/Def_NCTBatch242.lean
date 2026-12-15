-- Prove2me | Definitions.hex_cf.hex_19.Def_NCTBatch242
-- name    : NCTBatch242
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:00:38.487147+00:00
-- url     : https://prove2.me/theorems/cf19a3ff-990b-5fe9-8fc0-0a7774ac8e7d
-- title:
--   Computable field operations and the proof-system soundness bound
-- statement:
--   Programs implement the required arithmetic of finite fields. The estimates for the proof checks bound the loss in reconstructing a strategy for the original game.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/AnswerReduction/ArLpProofEqs.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.AnswerReduction.ArLpArith, MIPRE.Background.AnswerReduction.SoundPcp, MIPRE.Background.AnswerReduction.SoundSetup, MIPRE.Background.Tailored.AnswerReduction.ArParCoreCost, MIPRE.Background.Tailored.AnswerReduction.ArLpProof.

import Definitions.hex_23.hex_6a.Def_NCTBatch236
import Definitions.hex_29.hex_fd.Def_NCTBatch203
import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_94.hex_2d.Def_NCTBatch125
import Definitions.hex_27.hex_06.Def_NCTBatch230
import Definitions.hex_7e.hex_0b.Def_NCTBatch131

/- MIPRE.Background.Tailored.AnswerReduction.ArLpArith -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Field arithmetic, as programs

Slice P4h of `planning/aldous-lyons-track.md`: combinators for programs computing elements of
`F_{2^t}` in their Shoup bits, with the law that they compute a given field expression when their
arguments do: sums (`fAdd`), products (`fMul`), `0` and `1`, the assignment form `g (1 - g)`
(`fCert`), indexed sums (`fSum`, by folding `xorBits`) and comparisons (`fEq`). The proof check
of the answer-reduced game is written with them.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.LowDegree.BinaryPolynomial

/-! ## Summing bit strings -/

theorem esize_xorBits_le (a b : BitStr) : esize (xorBits a b) ≤ 4 * esize b + 1 := by
  have h1 := esize_bitStr_le (xorBits a b)
  have h2 : (xorBits a b).length ≤ b.length := by simp [xorBits]
  have h3 := length_le_esize_list b
  omega

/-- The sum of a list of bit strings, from an initial one, by folding `xorBits`. -/
def xorSumF : PolyTimeFun (List BitStr × BitStr) BitStr :=
  foldlAdd xorBitsProg (4 * Polynomial.X + 1) (by
    intro s a
    simp only [xorBitsProg_apply, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    have := esize_xorBits_le s a
    omega)

@[simp] theorem xorSumF_apply (l : List BitStr) (s : BitStr) :
    xorSumF (l, s) = l.foldl xorBits s := by
  simp [xorSumF]

variable {t : ℕ} {ht : 1 ≤ t}

/-- **The sum of field elements**, in their bits. -/
theorem foldl_xorBits_toBits (l : List (Fq t ht)) (s : Fq t ht) :
    (l.map (shoupBinField t ht).toBits).foldl xorBits ((shoupBinField t ht).toBits s) =
      (shoupBinField t ht).toBits (s + l.sum) := by
  induction l generalizing s with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.foldl_cons, shoupXorBits_correct, ih, List.sum_cons, add_assoc]

/-! ## Combinators -/

section Comb

variable {I : Type} [SizedEncoding I] (uT : PolyTimeFun I Unary)

/-- The sum of two field elements. -/
def fAdd (a b : PolyTimeFun I BitStr) : PolyTimeFun I BitStr := xorBitsProg.comp (a.pair b)

/-- The product of two field elements. -/
def fMul (a b : PolyTimeFun I BitStr) : PolyTimeFun I BitStr :=
  shoupMulProg.comp (uT.pair (a.pair b))

/-- The field element `0`. -/
def fZero : PolyTimeFun I BitStr := replicate.comp (uT.pair (const false))

/-- The field element `1`. -/
def fOne : PolyTimeFun I BitStr := oneBitsProg.comp (fZero uT)

/-- `g (1 - g)`, as `g (1 + g)` in characteristic `2`. -/
def fCert (a : PolyTimeFun I BitStr) : PolyTimeFun I BitStr := fMul uT a (fAdd (fOne uT) a)

/-- The sum of `f i` over `i < n`. -/
def fSum (f : PolyTimeFun (Unary × I) BitStr) (n : PolyTimeFun I Unary) : PolyTimeFun I BitStr :=
  xorSumF.comp ((mapR f (rangeU.comp n)).pair (fZero uT))

/-- Whether two field elements are equal. -/
def fEq (a b : PolyTimeFun I BitStr) : PolyTimeFun I Bool := ArrayProg.eqBits.comp (a.pair b)

variable {uT} {inp : I}

theorem fAdd_eq {a b : PolyTimeFun I BitStr} {x y : Fq t ht}
    (ha : a inp = (shoupBinField t ht).toBits x) (hb : b inp = (shoupBinField t ht).toBits y) :
    fAdd a b inp = (shoupBinField t ht).toBits (x + y) := by
  simp only [fAdd, comp_apply, pair_apply, xorBitsProg_apply, ha, hb, shoupXorBits_correct]

theorem fMul_eq (hT : uT inp = unary t) {a b : PolyTimeFun I BitStr} {x y : Fq t ht}
    (ha : a inp = (shoupBinField t ht).toBits x) (hb : b inp = (shoupBinField t ht).toBits y) :
    fMul uT a b inp = (shoupBinField t ht).toBits (x * y) := by
  simp only [fMul, comp_apply, pair_apply, hT, ha, hb, shoupMulProg_encoding]

theorem fZero_eq (hT : uT inp = unary t) : fZero uT inp = (shoupBinField t ht).toBits 0 := by
  simp only [fZero, comp_apply, pair_apply, hT, const_apply, replicate_apply, length_unary,
    zeros_eq t ht]

theorem fOne_eq (hT : uT inp = unary t) : fOne uT inp = (shoupBinField t ht).toBits 1 := by
  simp only [fOne, comp_apply, oneBitsProg_apply]
  exact shoupBinField_oneBits t ht _ (by simp [fZero, hT])

theorem fCert_eq (hT : uT inp = unary t) {a : PolyTimeFun I BitStr} {x : Fq t ht}
    (ha : a inp = (shoupBinField t ht).toBits x) :
    fCert uT a inp = (shoupBinField t ht).toBits (x * (1 - x)) := by
  rw [fCert, fMul_eq hT ha (fAdd_eq (fOne_eq hT) ha), CharTwo.sub_eq_add]

theorem fSum_eq (hT : uT inp = unary t) {f : PolyTimeFun (Unary × I) BitStr}
    {n : PolyTimeFun I Unary} {k : ℕ} (hn : n inp = unary k) (g : Fin k → Fq t ht)
    (hf : ∀ i : Fin k, f (unary i, inp) = (shoupBinField t ht).toBits (g i)) :
    fSum uT f n inp = (shoupBinField t ht).toBits (∑ i, g i) := by
  have hl : (mapR f (rangeU.comp n)) inp = (List.ofFn g).map (shoupBinField t ht).toBits := by
    simp only [mapR_apply, comp_apply, hn, rangeU_apply, length_unary, List.map_map]
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn, Function.comp_apply]
    exact hf ⟨i, by simpa using h1⟩
  simp only [fSum, comp_apply, pair_apply, xorSumF_apply, hl]
  rw [fZero_eq (ht := ht) hT, foldl_xorBits_toBits, zero_add, List.sum_ofFn]

theorem fEq_eq {a b : PolyTimeFun I BitStr} {x y : Fq t ht}
    (ha : a inp = (shoupBinField t ht).toBits x) (hb : b inp = (shoupBinField t ht).toBits y) :
    fEq a b inp = decide (x = y) := by
  have hi : Function.Injective (shoupBinField t ht).toBits := by
    intro u v h
    simpa only [(shoupBinField t ht).ofBits_toBits] using congrArg (shoupBinField t ht).ofBits h
  simp only [fEq, comp_apply, pair_apply, ArrayProg.eqBits_apply, ha, hb, hi.eq_iff]

end Comb

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.AnswerReduction.SoundPcp -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Soundness of answer reduction: the PCP's soundness

Piece AR-5e of `planning/answer-reduction.md`, concluded (`lem:ar-ora`): the hypothesis
`PcpSound` of `SoundDecoded` holds for the answer-reduced verifier's game check, with the decoder
`decAns`, which reads a polynomial's Boolean values as the answer vector of a short answer.

An outcome `f` of the extracted `J` carries a PCP proof (`pcpOf`): its five answer polynomials
are `f`'s first five components read on their blocks, its constraint polynomials are the rest.
When `f` is placed on its blocks, the evaluations the game check reads are that proof's
(`eval_ofProof_pcpOf`), so the check accepting at more than half the points is the PCP verifier
accepting the proof there, and the PCP decider's soundness (`SAT.PcpDecider.soundness`) decodes
the proof's first two answer polynomials to answers the input decider accepts. Those answers are
at most `inAns` long, since the input decider rejects longer ones, and the answer vector
determines a short answer (`SAT.answerVec_injective`), so they are what `decAns` returns.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL MIPRE.LIDT MIPRE.LowDegree SAT Pcp Cost

/-! ## The decoder -/

section Decode

variable (P : PcpParams) (hk : 1 ≤ P.k) (B' : ℕ)

open Classical in
/-- **The decoder**: the answer of length at most `B'` whose answer vector a polynomial's Boolean
values are, where there is one. -/
def decAns (g : MvPolynomial (Fin P.m) (Fq P hk)) : Verifier.Answers B' :=
  if h : ∃ a : Verifier.Answers B', coded g = answerVec (Fq P hk) P.m a.1 then h.choose
  else default

/-- **The decoder returns the answer a polynomial encodes**, when answers of length `B'` fit in
the first half of the `2^m` positions. -/
theorem decAns_eq (h2 : 2 * B' ≤ 2 ^ P.m) {g : MvPolynomial (Fin P.m) (Fq P hk)} {a : BitStr}
    (ha : a.length ≤ B') (hg : coded g = answerVec (Fq P hk) P.m a) :
    decAns P hk B' g = ⟨a, ha⟩ := by
  have hex : ∃ a' : Verifier.Answers B', coded g = answerVec (Fq P hk) P.m a'.1 :=
    ⟨⟨a, ha⟩, hg⟩
  rw [decAns, dif_pos hex]
  have h' := hex.choose.2
  apply Subtype.ext
  show hex.choose.1 = a
  exact answerVec_injective P.m (by omega) (by omega) (hex.choose_spec.symm.trans hg)

end Decode

/-! ## The PCP proof an outcome carries -/

section Proof

variable (P : PcpParams) (hk : 1 ≤ P.k) [NeZero P.m]

/-- **The PCP proof an outcome of `J` carries**: its first five components read on their blocks,
then the remaining `m' + 1` as the constraint polynomials. -/
def pcpOf (f : Poly6 P hk) : PcpProof P (Fq P hk) where
  g i := gPoly P hk i f
  c j := (f ⟨j + 5, by have := j.isLt; omega⟩).toMv
  degreeOf_g _ i := LowIndDegPoly.degreeOf_toMv_le _ i
  degreeOf_c _ i := LowIndDegPoly.degreeOf_toMv_le _ i

/-- **The evaluations of a placed outcome are its proof's**: the sixth copy's data built from the
proof evaluates as the outcome does. -/
theorem eval_ofProof_pcpOf {f : Poly6 P hk} (hbl : BlockLocal P hk f) (z : Fin P.m' → Fq P hk) :
    (fun j => MvPolynomial.eval z ((ofProof hk (pcpOf P hk f)).c j)) = fun j => (f j).eval z := by
  funext j
  simp only [ofProof, pcpOf]
  split_ifs with h
  · conv_rhs => rw [show j = blk P ⟨j, h⟩ from Fin.ext rfl, hbl ⟨j, h⟩]
    rw [MvPolynomial.eval_rename, gPoly, LowIndDegPoly.eval_toMv, liftBlk,
      LowIndDegPoly.eval_liftIdx (blockEmb_injective _)]
    rfl
  · rw [LowIndDegPoly.eval_toMv]
    congr 2
    exact Fin.ext (by simp only; omega)

end Proof

/-! ## The PCP's soundness, for the answer-reduced verifier -/

section Final

variable (PD : PcpDecider) (lam mu sigma : ℕ) {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ)

local notation "F" => family PD lam mu sigma

/-- **The PCP's soundness, as the decoded strategy needs it**, for the answer-reduced verifier's
game check and the decoder `decAns`. -/
theorem pcpSound (hF : ShoupField PD) (hlam : 1 ≤ lam) (hmu : 1 ≤ mu)
    (hV : V.Within n (inBudget lam mu n)) (hsz : V.decider.size ≤ sigma) :
    PcpSound V n ((F).par n) ((F).hk n) (chk PD V lam mu sigma n) (inAns lam mu n)
      (decAns ((F).par n) ((F).hk n) (inAns lam mu n)) := by
  intro y f hbl hcnt
  have hE : PD.fld (PD.params n (tPcp lam mu n) (arQ lam mu n) sigma).k
      (PD.odd_k n (tPcp lam mu n) (arQ lam mu n) sigma) = fld ((F).par n) ((F).hk n) := by
    rw [hF]; rfl
  have hS := PD.soundness V.decider n (tPcp lam mu n) (arQ lam mu n) sigma _ _
    (valid_of V lam mu sigma n hlam hmu hV hsz y)
  rw [hE] at hS
  have hset : (univ.filter fun z => chk PD V lam mu sigma n y z (fun j => (f j).eval z) = true)
      = univ.filter fun z => PD.verify (pcpInput V.decider.prog n (tPcp lam mu n) (arQ lam mu n)
          sigma (toBits ((V.sampler.cl n .alice).eval y)) (toBits ((V.sampler.cl n .bob).eval y))
          ((pcpOf ((F).par n) ((F).hk n) f).rawView (fld ((F).par n) ((F).hk n)) z).1
          ((pcpOf ((F).par n) ((F).hk n) f).rawView (fld ((F).par n) ((F).hk n)) z).2) = true :=
    Finset.filter_congr fun z _ => by
      rw [← eval_ofProof_pcpOf _ _ hbl z]
      simp only [chk, gameCheck, PcpProof.rawView]
      rw [vecBits_ofProof]
  have hcard : Fintype.card (Fin ((F).par n).m' → Fq ((F).par n) ((F).hk n))
      = ((F).par n).q ^ ((F).par n).m' := by
    rw [Fintype.card_fun, Fintype.card_fin, card_fq]
    rfl
  rw [hset, hcard] at hcnt
  obtain ⟨ap, bp, hap, hbp, hacc, h0, h1⟩ := hS (pcpOf ((F).par n) ((F).hk n) f) hcnt
  have hacc' := hacc.accepts
  have hlen : ap.length ≤ inAns lam mu n ∧ bp.length ≤ inAns lam mu n := by
    by_contra hc
    rw [not_and_or, not_le, not_le] at hc
    exact hV.rejectsLong _ _ _ _ hc hacc'
  have hAT : inAns lam mu n ≤ tPcp lam mu n := show 2 ^ arQ lam mu n ≤ _ from
    Nat.pow_le_pow_right (by norm_num)
    (by have := Nat.le_mul_of_pos_right (arQ lam mu n + 5) (show 0 < mu + 1 by omega); omega)
  have h2 : 2 * inAns lam mu n ≤ 2 ^ ((F).par n).m :=
    (Nat.mul_le_mul_left 2 hAT).trans (PD.two_mul_le n (tPcp lam mu n) (arQ lam mu n) sigma)
  have hd0 := decAns_eq ((F).par n) ((F).hk n) (inAns lam mu n) h2 hlen.1 h0
  have hd1 := decAns_eq ((F).par n) ((F).hk n) (inAns lam mu n) h2 hlen.2 h1
  change (V.seeded n (inAns lam mu n)).D ((V.sampler.cl n .alice).eval y)
    ((V.sampler.cl n .bob).eval y) (decAns ((F).par n) ((F).hk n) (inAns lam mu n)
      ((pcpOf ((F).par n) ((F).hk n) f).g 0)) (decAns ((F).par n) ((F).hk n) (inAns lam mu n)
      ((pcpOf ((F).par n) ((F).hk n) f).g 1)) = true
  rw [hd0, hd1]
  simpa [SeededGame.ofCL, Verifier.game] using hacc'

/-- **The input verifier's value from a projective strategy for the answer-reduced typed game**,
in a bipartite model where the low-individual-degree test is sound and a value model where
oracularization is sound that dominates it: at least `1 - 24 √(7 errD)`, `errD` the combined error
of the strategy's analysis. -/
theorem val_ge_of_typedGame {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜]
    [StarRing 𝒜] [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜]
    [StarOrderedRing 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}
    (hL : LIDT.Simul.SoundIn M) {ω : ValueModel} (hω : ω.OracularSound) (hdom : ω.Dominates M)
    (hF : ShoupField PD) (hlam : 1 ≤ lam) (hmu : 1 ≤ mu)
    (hV : V.Within n (inBudget lam mu n)) (hsz : V.decider.size ≤ sigma) (B : ℕ)
    (T : M.ProjStrat (typedGame V n ((F).par n) ((F).hk n) ((F).sel n) ((F).sel' n)
      (chk PD V lam mu sigma n) B)) :
    1 - 24 * √(7 * errD V n ((F).par n) ((F).hk n) ((F).sel n) ((F).sel' n)
        (chk PD V lam mu sigma n) B T) ≤ V.val ω n (inAns lam mu n) :=
  val_ge_decoded V n ((F).par n) ((F).hk n) ((F).sel n) ((F).sel' n)
    (chk PD V lam mu sigma n) B T hL (inAns lam mu n)
    (decAns ((F).par n) ((F).hk n) (inAns lam mu n)) hω hdom
    (pcpSound PD lam mu sigma V n hF hlam hmu hV hsz)

end Final

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.AnswerReduction.SoundSetup -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Soundness of answer reduction: the setup

Piece AR-5a of `planning/answer-reduction.md` (`lem:ar-soundness-setup`): a strategy for the
answer-reduced verifier's game at the answer cut, of value at least `1 - ε`, gives a strategy for
the typed answer-reduced game (`typedGame`, with the predicate `typedPred`) of value at least
`1 - 16^{54} ε`, on the same state (`typedStrategy_value_ge`). This is the detyping restriction in
a bipartite model (`CL.Detyping.restrict_povmValue_ge`), after reading the compiled verifier's
questions in the finite detyped game (`CL.Detyping.DeciderProgram.vectorEquiv`), through the typed
decider's acceptance law (`typedPredicate_eq`).

The strategy stays a projective strategy in a bipartite model (`BipartiteModel.ProjStrat`): two
families of projective measurements, one per player. The paper symmetrizes it first
(`lem:symmetric-strat`); the Lean does not, and derives every relation for each ordered pair of
players from the ordered pair of types that carries it.
-/

noncomputable section

namespace MIPRE.AnswerReduction

open Finset MIPRE.CL SAT Pcp Cost

variable (PD : PcpDecider) (lam mu sigma : ℕ) {ℓ : ℕ} (V : Verifier (ℓ + 1)) (n : ℕ)

local notation "F" => family PD lam mu sigma

/-- The typed answer-reduced game of `V` at index `n`, at the answer cut. -/
abbrev arTypedGame :=
  typedGame V n ((F).par n) ((F).hk n) ((F).sel n) ((F).sel' n) (chk PD V lam mu sigma n)
    (cutVal ((F).par n))

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}

set_option synthInstance.maxSize 1024 in
/-- The finite detyped game the answer-reduced verifier's game at the answer cut numbers. The
derived decidable equality of the types is large, and its question set's `Fintype` instance
needs a larger instance search. -/
abbrev arFiniteGame :=
  CL.Detyping.game graph
    (CL.Detyping.DeciderProgram.sourceFamily (typedSampler V.sampler PD lam mu sigma) n)
    (CL.Detyping.DeciderProgram.typedPredicate (typedSampler V.sampler PD lam mu sigma)
      (typedDecider PD V lam mu sigma) (arCut PD lam mu sigma) n)

set_option synthInstance.maxSize 1024 in
set_option maxRecDepth 10000 in
/-- **The typed strategy** of a projective strategy, in a bipartite model, for the answer-reduced
verifier's game at the answer cut: the strategy read in the finite detyped game its questions
number (`CL.Detyping.DeciderProgram.vectorEquiv`), then detyping's restriction to the fixed graph
views, read in the typed game with the predicate `typedPred`. The same measurements, asked at
other questions: projective, on the same state. -/
def typedStrategy (R : M.ProjStrat
    ((arVerifier PD lam mu sigma V).game n (cutVal (arPar PD lam mu sigma n)))) :
    M.ProjStrat (arTypedGame PD lam mu sigma V n) :=
  (R.relabel (arFiniteGame PD lam mu sigma V n)
    (CL.Detyping.DeciderProgram.vectorEquiv _) (CL.Detyping.DeciderProgram.vectorEquiv _)
    (Equiv.refl _) (Equiv.refl _)).restrict _ (CL.Detyping.question graph false)
    (CL.Detyping.question graph true)

set_option synthInstance.maxSize 1024 in
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
/-- **Detyping soundness for answer reduction**, in a bipartite model: the typed strategy loses at
most a factor `16^{54}` in failure probability. -/
theorem typedStrategy_value_ge (R : M.ProjStrat
    ((arVerifier PD lam mu sigma V).game n (cutVal (arPar PD lam mu sigma n))))
    {ε : ℝ} (hR : 1 - ε ≤ R.value) :
    1 - (16 : ℝ) ^ Fintype.card ArTy * ε ≤ (typedStrategy PD lam mu sigma V n R).value := by
  set R' := R.relabel (arFiniteGame PD lam mu sigma V n)
    (CL.Detyping.DeciderProgram.vectorEquiv _) (CL.Detyping.DeciderProgram.vectorEquiv _)
    (Equiv.refl _) (Equiv.refl _) with hR'
  have hv : R'.value = R.value :=
    R.value_relabel _ _ _ _ _
      (fun x y => (CL.Detyping.DeciderProgram.verifier_game_mu graph
        (typedSampler V.sampler PD lam mu sigma) (typedDecider PD V lam mu sigma)
        (arCut PD lam mu sigma) (by unfold level; omega) (total PD V lam mu sigma) n x y).symm)
      (fun x y a b => (CL.Detyping.DeciderProgram.verifier_game_D graph
        (typedSampler V.sampler PD lam mu sigma) (typedDecider PD V lam mu sigma)
        (arCut PD lam mu sigma) (by unfold level; omega) (total PD V lam mu sigma) n x y a b).symm)
  have h := CL.Detyping.restrict_povmValue_ge M R.ψ_unit graph (fun _ _ _ => trivial)
    graph_nonempty
    (CL.Detyping.DeciderProgram.sourceFamily (typedSampler V.sampler PD lam mu sigma) n)
    (fun w t => (typedSampler V.sampler PD lam mu sigma).cl_exactlyOn n (Player.ofBool w) t)
    (by unfold level; omega)
    (CL.Detyping.DeciderProgram.typedPredicate (typedSampler V.sampler PD lam mu sigma)
      (typedDecider PD V lam mu sigma) (arCut PD lam mu sigma) n) R'.PA R'.PB
    (show 1 - ε ≤ R'.value by rw [hv]; exact hR)
  refine h.trans (le_of_eq (M.povmValue_congr_game ?_ ?_ _ _))
  · exact fun _ _ => rfl
  · exact fun p q a b => typedPredicate_eq PD lam mu sigma V n p q a b

end MIPRE.AnswerReduction

end

end

/- MIPRE.Background.Tailored.AnswerReduction.ArParCoreCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The running time of the parameter program

Slice P4i of `planning/aldous-lyons-track.md`: the parameter program `arParCore κ` runs within
`(c (W + 1)^m X^e)^{μ + 1}` for every `W ≥ (λn + 1)^μ + σ + λ + n` (`arParCore_time`), the
routine's `ArRoutine.ParTime`.

Its loops run as long as the values they write: `Q, μ, σ` (the budgets' routine, by
`MIPRE.AnswerReduction.budCore_time`), `r`, `s` and `2^j`. All of them are dominated
(`vals_pdom`): `◇ = (μ + 2)(Q + 4)` and `K = E₁ (μ + 1)(oW + Q + 4)` are products of quantities
below `W` and below `μ + 1`, which the exponent `μ + 1` of the bound absorbs (`PDom.ofLeK`);
`T = 2^K` is only written in binary, of `K + 1` bits; `r ≤ c (|T| + |σ'| + 1)` and
`s ≤ P(|n| + |T| + Q + σ')` by the window describer's bounds; and `2^j ≤ 2m + 1`. The sizes of
the data between the stages are dominated as the outputs of runs (`PRuns.size_le`).
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT MIPRE.Pipeline CL.Detyping.Program

namespace ArPar

/-- **The running time of a loop stage**: the data and the number written dominated. -/
theorem pushU_time (g : PolyTimeFun Data ℕ) (c m e c' m' e' : ℕ) : ∃ C M E, ∀ {W X K : ℕ}
    (x : Data), 1 ≤ X → PDom W X K c m e x.size → PDom W X K c' m' e' (g x) →
    PRuns W X K C M E (pushU g) x (.cons (encode (unary (g x))) x) := by
  obtain ⟨cu, mu, eu, hu⟩ := PRuns.toUnary c' m' e'
  obtain ⟨cs, ms, es, hs⟩ := PRuns.stage (ap₂ treePair (encoded.comp g) (PolyTimeFun.id Data))
    AnswerReduction.ParRoutine.postKeep c m e cu mu eu
  exact ⟨_, _, _, fun {W X K} x hX hx hv => by
    have h := hs (W := W) (K := K) toUnaryProg_closed x (encode (g x)) x _ hX (by simp) hx
      (hu (W := W) (K := K) (g x) hX hv)
    simp only [AnswerReduction.ParRoutine.postKeep, ap₂_apply, treePair_apply, fst_apply,
      snd_apply] at h
    exact h⟩

theorem two_pow_size_le (m : ℕ) : 2 ^ Nat.size m ≤ 2 * m + 1 := by
  rcases h : Nat.size m with _ | k
  · simp
  · have : 2 ^ k ≤ m := Nat.lt_size.mp (by omega)
    rw [pow_succ]
    omega

theorem size_le_self (m : ℕ) : Nat.size m ≤ m := Nat.size_le.mpr Nat.lt_two_pow_self

/-- **The values the loops write are dominated.** -/
theorem vals_pdom (κ : Params.ArConsts) : ∃ c m e, ∀ {W X : ℕ} (lam mu sigma n : ℕ), 1 ≤ X →
    AnswerReduction.arg lam mu sigma n ≤ W →
    PDom W X mu c m e (Params.pQ lam mu n + mu + sigma + Params.pR κ lam mu sigma n +
      Params.pS κ lam mu sigma n + 2 ^ Params.pJ κ lam mu sigma n) := by
  obtain ⟨cr, hr⟩ := windowDescriber.r₀_le
  obtain ⟨P, hP⟩ := windowDescriber.s₀_le
  exact ⟨_, _, _, fun {W X} lam mu sigma n hX hW => by
    simp only [AnswerReduction.arg] at hW
    -- the atoms
    have hQW : Params.pQ lam mu n ≤ W := by show (lam * n + 1) ^ mu ≤ W; omega
    have eDm : Params.pDm lam mu n = (mu + 1 + 1) * (Params.pQ lam mu n + 4) := rfl
    have eK : Params.pK κ lam mu n =
        κ.E₁ * (mu + 1) * (3 * Params.pQ lam mu n + 3 * Params.pDm lam mu n + 10) := by
      simp only [Params.pK, Params.pOW, Params.pEll]
      ring
    have eSig : Params.pSig κ lam mu sigma n =
        κ.c₀ + 5 * sigma + 4 * (Params.pQ lam mu n + Params.pDm lam mu n) + 8 := rfl
    have eT : Nat.size (Params.pT κ lam mu n) = Params.pK κ lam mu n + 1 := Nat.size_pow
    have hsS := size_le_self (Params.pSig κ lam mu sigma n)
    have hsn := size_le_self n
    have eR : Params.pR κ lam mu sigma n ≤
        cr * (Params.pK κ lam mu n + 1 + Params.pSig κ lam mu sigma n + 1) := by
      refine (hr _ _).trans (Nat.mul_le_mul_left _ ?_)
      rw [eT]
      omega
    have eS : Params.pS κ lam mu sigma n ≤ P.eval (n + Params.pK κ lam mu n + 1 +
        Params.pQ lam mu n + Params.pSig κ lam mu sigma n) := by
      refine (hP _ _ _ _).trans (polynomial_eval_mono _ ?_)
      rw [eT]
      omega
    have eM : (Params.pL κ lam mu sigma n).m = 4 * Params.pQ lam mu n +
        3 * Params.pDm lam mu n + 3 * Params.pR κ lam mu sigma n + Params.pS κ lam mu sigma n +
          15 := by
      simp only [PcpDims.m, PcpDims.nIn, PcpDims.oW, Params.pL_ℓ, Params.pL_dm, Params.pL_r,
        Params.pL_s, Params.pEll]
      omega
    have e2J := two_pow_size_le (Params.pL κ lam mu sigma n).m
    -- the bounds
    have hQ : PDom W X mu 1 1 0 (Params.pQ lam mu n) := PDom.ofLeW hQW
    have hσ : PDom W X mu 1 1 0 sigma := PDom.ofLeW (by omega)
    have hn : PDom W X mu 1 1 0 n := PDom.ofLeW (by omega)
    have hμ : PDom W X mu 2 0 0 (mu + 1) := PDom.ofLeK le_rfl
    have hDm := ((hμ.add hX (PDom.const 1)).mul (hQ.add hX (PDom.const 4))).of_le
      (le_of_eq eDm)
    have hK := (((PDom.const κ.E₁).mul hμ).mul ((((PDom.const 3).mul hQ).add hX
      ((PDom.const 3).mul hDm)).add hX (PDom.const 10))).of_le (le_of_eq eK)
    have hS' := ((((PDom.const κ.c₀).add hX ((PDom.const 5).mul hσ)).add hX ((PDom.const 4).mul
      (hQ.add hX hDm))).add hX (PDom.const 8)).of_le (le_of_eq eSig)
    have hR := ((PDom.const cr).mul ((((hK.add hX (PDom.const 1)).add hX hS').add hX
      (PDom.const 1)))).of_le eR
    have hS := ((((((hn.add hX hK).add hX (PDom.const 1)).add hX hQ).add hX hS').poly hX P)).of_le
      eS
    have hM := (((((((PDom.const 4).mul hQ).add hX ((PDom.const 3).mul hDm)).add hX
      ((PDom.const 3).mul hR)).add hX hS).add hX (PDom.const 15)))
    have h2J := (((PDom.const 2).mul hM).add hX (PDom.const 1)).of_le
      (show 2 ^ Params.pJ κ lam mu sigma n ≤ 2 * (4 * Params.pQ lam mu n +
        3 * Params.pDm lam mu n + 3 * Params.pR κ lam mu sigma n + Params.pS κ lam mu sigma n +
          15) + 1 by rw [← eM]; exact e2J)
    exact (((((hQ.add hX (hμ.of_le (Nat.le_succ mu))).add hX hσ).add hX hR).add hX hS).add hX
      h2J)⟩

end ArPar

open ArPar AnswerReduction.ParRoutine in
/-- **The running time of the parameter program**: within `(c (W + 1)^m X^e)^{μ + 1}` for every
`W ≥ (λn + 1)^μ + σ + λ + n`. -/
theorem arParCore_time (κ : Params.ArConsts) : ∃ c m e, ∀ {W X : ℕ} (lam mu sigma n : ℕ),
    1 ≤ X → AnswerReduction.arg lam mu sigma n ≤ W →
    PRuns W X mu c m e (arParCore κ) (encode (((lam, mu, sigma), n) : (ℕ × ℕ × ℕ) × ℕ))
      (encode (arParams (Params.pTw κ lam mu sigma n) (Params.pJ κ lam mu sigma n) Params.pD
        (Params.pL κ lam mu sigma n) (Params.pExtra κ lam mu sigma n))) := by
  obtain ⟨cb, mb, eb, hb⟩ := AnswerReduction.budCore_time
  obtain ⟨cA, mA, eA, hA⟩ := PRuns.stage (ap₂ treePair (PolyTimeFun.id Data)
    (PolyTimeFun.id Data)) postKeep AnswerReduction.linC 1 0 cb mb eb
  obtain ⟨cv, mv, ev, hv⟩ := vals_pdom κ
  obtain ⟨c2, m2, e2, h2⟩ := pushU_time gQ cA mA eA cv mv ev
  obtain ⟨c3, m3, e3, h3⟩ := pushU_time gMu c2 m2 e2 cv mv ev
  obtain ⟨c4, m4, e4, h4⟩ := pushU_time gSig c3 m3 e3 cv mv ev
  obtain ⟨c5, m5, e5, h5⟩ := PRuns.ptf (f6 κ) c4 m4 e4
  obtain ⟨c6, m6, e6, h6⟩ := pushU_time gR c5 m5 e5 cv mv ev
  obtain ⟨c7, m7, e7, h7⟩ := pushU_time gS c6 m6 e6 cv mv ev
  obtain ⟨c8, m8, e8, h8⟩ := pushU_time g2J c7 m7 e7 cv mv ev
  obtain ⟨c9, m9, e9, h9⟩ := PRuns.ptf (f10 κ) c8 m8 e8
  exact ⟨_, _, _, fun {W X} lam mu sigma n hX hW => by
    have V := hv lam mu sigma n hX hW (W := W)
    have hW' := hW
    simp only [AnswerReduction.arg] at hW'
    have el := esize_nat_le_four lam
    have em := esize_nat_le_four mu
    have es := esize_nat_le_four sigma
    have en := esize_nat_le_four n
    have hX0 := AnswerReduction.size_X0 lam mu sigma n
    have h2p := Nat.zero_le (2 ^ Params.pJ κ lam mu sigma n)
    have S1 := hA (W := W) (K := mu) budCore_closed (x0 lam mu sigma n) (x0 lam mu sigma n)
      (x0 lam mu sigma n) _ hX (by simp)
      (AnswerReduction.pdLin hX (by simp only [x0, encode_prod] at hX0 ⊢; omega))
      (hb (W := W) lam mu sigma n hX (by show (lam * n + 1) ^ mu ≤ W; omega) (by omega)
        (by omega) (by omega))
    simp only [postKeep, ap₂_apply, treePair_apply, fst_apply, snd_apply] at S1
    have S2 := h2 (W := W) (K := mu) (x1 lam mu sigma n) hX S1.size_le
      (V.of_le (by rw [gQ_apply]; omega))
    rw [gQ_apply] at S2
    have S3 := h3 (W := W) (K := mu) (x2 lam mu sigma n) hX S2.size_le
      (V.of_le (by rw [gMu_apply]; omega))
    rw [gMu_apply] at S3
    have S4 := h4 (W := W) (K := mu) (x3 lam mu sigma n) hX S3.size_le
      (V.of_le (by rw [gSig_apply]; omega))
    rw [gSig_apply] at S4
    have S5 := h5 (W := W) (K := mu) (x4 lam mu sigma n) hX
      (by simpa only [esize_data] using S4.size_le)
    rw [encode_data, f6_apply] at S5
    have S6 := h6 (W := W) (K := mu) (y6 κ lam mu sigma n) hX S5.size_le
      (V.of_le (by rw [gR_apply]; omega))
    rw [gR_apply] at S6
    have S7 := h7 (W := W) (K := mu) (y7 κ lam mu sigma n) hX S6.size_le
      (V.of_le (by rw [gS_apply]; omega))
    rw [gS_apply] at S7
    have S8 := h8 (W := W) (K := mu) (y8 κ lam mu sigma n) hX S7.size_le
      (V.of_le (by rw [g2J_apply]; omega))
    rw [g2J_apply] at S8
    have S9 := h9 (W := W) (K := mu) (y9 κ lam mu sigma n) hX
      (by simpa only [esize_data] using S8.size_le)
    rw [encode_data, f10_apply] at S9
    have c := fun g => pushU_closed g
    exact PRuns.seq hX (tailProg_closed κ) S1 <|
      PRuns.seq hX (seqProg_closed (c _) <| seqProg_closed (c _) <|
        seqProg_closed (PolyTimeFun.closed _) <| seqProg_closed (c _) <| seqProg_closed (c _) <|
        seqProg_closed (c _) (PolyTimeFun.closed _)) S2 <|
      PRuns.seq hX (seqProg_closed (c _) <| seqProg_closed (PolyTimeFun.closed _) <|
        seqProg_closed (c _) <| seqProg_closed (c _) <| seqProg_closed (c _)
          (PolyTimeFun.closed _)) S3 <|
      PRuns.seq hX (seqProg_closed (PolyTimeFun.closed _) <| seqProg_closed (c _) <|
        seqProg_closed (c _) <| seqProg_closed (c _) (PolyTimeFun.closed _)) S4 <|
      PRuns.seq hX (seqProg_closed (c _) <| seqProg_closed (c _) <| seqProg_closed (c _)
        (PolyTimeFun.closed _)) S5 <|
      PRuns.seq hX (seqProg_closed (c _) <| seqProg_closed (c _) (PolyTimeFun.closed _)) S6 <|
      PRuns.seq hX (seqProg_closed (c _) (PolyTimeFun.closed _)) S7 <|
      PRuns.seq hX (PolyTimeFun.closed _) S8 S9⟩

end MIPRE.Tailored.AnsRed.Typed

end

end

/- MIPRE.Background.Tailored.AnswerReduction.ArLpProof -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The proof check, as a program

Slice P4h of `planning/aldous-lyons-track.md`: the constraints of the proof check of the
answer-reduced game (`Typed.proofCons`) at the oracle's point question, computed by a program
from the parameters, the point, the oracle's readable answer and the seed's circuit.

* `circValF`: the circuit polynomial at the point, by the circuit evaluator of
  `MIPRE.SAT.Circuit.circuitBits` (`circValF_eq`).
* `guardF`: the readable checks of the proof check, the formula check and the six assignment
  checks, on the oracle's decoded readable answer (`guardF_eq`, `PassesR`). Each is a comparison
  of two field expressions in the point's coordinates and the readable values, written with the
  combinators of `ArLpArith`; the positions of the readable values are the slots' indices
  `idxO`, computed from the parameters (`wAt_slot`).

The proof check's linear equations, its constraints when the guard holds, follow.
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.LowDegree.BinaryPolynomial
  MvPolynomial

variable {t : ℕ} {ht : 1 ≤ t}

/-! ## The circuit polynomial at a point -/

/-- **The circuit polynomial at a point**, on `(t, nIn, s, the point's coordinates, the gates)`:
the evaluator of the circuit on the coordinates of its `nIn` inputs and `s` gates. -/
def circValF : PolyTimeFun (Unary × Unary × Unary × List BitStr × List Gate) BitStr :=
  let pts := fst.comp (snd.comp (snd.comp snd))
  let nIn := fst.comp snd
  Circuit.circuitBitsProg.comp ((shoupLowerCoeffs.comp fst).pair
    ((take.comp (pts.pair nIn)).pair ((take.comp ((drop.comp (pts.pair nIn)).pair
      (fst.comp (snd.comp snd)))).pair (snd.comp (snd.comp (snd.comp snd))))))

theorem getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, Option.getD_some]

/-- **The evaluator computes the circuit polynomial** at a point whose coordinates are given. -/
theorem circValF_eq {m : ℕ} (C : Circuit) (hC : C.WellFormed) (hm : C.inputs + C.size = m)
    (q : Fin m → Fq t ht) (pts : List BitStr)
    (hpts : ∀ i : Fin m, pts.getD i [] = (shoupBinField t ht).toBits (q i)) :
    circValF (unary t, unary C.inputs, unary C.size, pts, C.gates) =
      (shoupBinField t ht).toBits
        (eval q (rename (Fin.cast hm) (C.finiteArith (F := Fq t ht)))) := by
  have hlen : m ≤ pts.length := by
    by_contra h
    replace h : pts.length < m := Nat.lt_of_not_le h
    cases m with
    | zero => omega
    | succ m =>
      have := hpts ⟨m, by omega⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega),
        Option.getD_none] at this
      have h2 := congrArg List.length this
      simp only [List.length_nil, BinField.length_toBits] at h2
      omega
  have hw : ∀ i (hi : i < m), (pts[i]'(by omega)).length = t := by
    intro i hi
    rw [← getD_eq_getElem pts [] (by omega), hpts ⟨i, hi⟩, BinField.length_toBits]
  set x := pts.take C.inputs
  set w := (pts.drop C.inputs).take C.size
  have hxl : x.length = C.inputs := by simp [x]; omega
  have hwl : w.length = C.size := by simp [w]; omega
  have hp : shoupLowerCoeffs (unary t) ≠ [] := by
    intro h
    have := shoupLowerCoeffs_length t ht
    rw [h] at this
    simp at this
    omega
  have hpl := shoupLowerCoeffs_length t ht
  have hx : ∀ b ∈ x, b.length = (shoupLowerCoeffs (unary t)).length := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    simp only [x, List.getElem_take, hpl]
    exact hw i (by simp [x] at hi; omega)
  have hw' : ∀ b ∈ w, b.length = (shoupLowerCoeffs (unary t)).length := by
    intro b hb
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
    simp only [w, List.getElem_take, List.getElem_drop, hpl]
    exact hw _ (by simp [w] at hi; omega)
  have hev := Circuit.evalBits_circuitBits_finite C hC (shoupRoot t ht) _ hp
    (shoupRoot_equation t ht) x w hxl hwl hx hw'
  have hfun : (Fin.addCases (fun i => evalBits (shoupRoot t ht) (x.getD i []))
      (fun j => evalBits (shoupRoot t ht) (w.getD j [])) : Fin (C.inputs + C.size) → Fq t ht) =
      q ∘ Fin.cast hm := by
    funext k
    refine Fin.addCases (fun i => ?_) (fun j => ?_) k
    · rw [Fin.addCases_left, Function.comp_apply]
      have hi : (i : ℕ) < m := by omega
      rw [show x.getD i [] = pts.getD i [] by
        simp only [x, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos i.2]]
      rw [hpts ⟨i, hi⟩, shoupRoot_eval_toBits]
      rfl
    · rw [Fin.addCases_right, Function.comp_apply]
      have hj : C.inputs + (j : ℕ) < m := by omega
      rw [show w.getD j [] = pts.getD (C.inputs + j) [] by
        simp only [w, List.getD_eq_getElem?_getD, List.getElem?_take, if_pos j.2,
          List.getElem?_drop]]
      rw [hpts ⟨_, hj⟩, shoupRoot_eval_toBits]
      rfl
  rw [hfun, ← eval_rename] at hev
  have hl : (Circuit.circuitBits (shoupLowerCoeffs (unary t)) x w C.gates).length = t :=
    (Circuit.length_circuitBits C _ x w).trans hpl
  have hc : circValF (unary t, unary C.inputs, unary C.size, pts, C.gates) =
      Circuit.circuitBits (shoupLowerCoeffs (unary t)) x w C.gates := by
    simp only [circValF, comp_apply, pair_apply, fst_apply, snd_apply, take_apply, drop_apply,
      length_unary, Circuit.circuitBitsProg_apply, x, w]
  rw [hc]
  apply (shoupRoot_eval_eq_iff t ht _ _ hl (BinField.length_toBits _ _)).mp
  rw [hev, shoupRoot_eval_toBits]

/-! ## The input of the proof check -/

/-- The input of the proof check: the parameters, the offset `o` of the oracle's answer, `N`, the
coordinates of the point, the oracle's readable answer and the gates of the seed's circuit. -/
abbrev PrfIn : Type := ArParams × Unary × Unary × List BitStr × BitStr × List Gate

def rP : PolyTimeFun PrfIn ArParams := fst
def rO : PolyTimeFun PrfIn Unary := fst.comp snd
def rN : PolyTimeFun PrfIn Unary := fst.comp (snd.comp snd)
def rPts : PolyTimeFun PrfIn (List BitStr) := fst.comp (snd.comp (snd.comp snd))
def rA : PolyTimeFun PrfIn BitStr := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def rG : PolyTimeFun PrfIn (List Gate) := snd.comp (snd.comp (snd.comp (snd.comp snd)))

/-- `nIn`, the number of the circuits' inputs. -/
def nInF : PolyTimeFun ArParams Unary :=
  ap₂ append (ap₂ append (ap₂ append (ap₂ append (ap₂ append pL (uC 1)) (ap₂ append pL (uC 1)))
    (ap₂ append oWF (uC 1))) ((AnswerReduction.ParRoutine.timesU 3).comp pR)) (uC 6)

/-- `R`, the oracle's readable count `6 + m + 2ℓ + ◇' + 3r`. -/
def rcF : PolyTimeFun ArParams Unary :=
  ap₂ append (uC 6) (ap₂ append mF (ap₂ append pL (ap₂ append pL (ap₂ append oWF
    ((AnswerReduction.ParRoutine.timesU 3).comp pR)))))

section ParamValues

variable (t j d : ℕ) (L : PcpDims) (e : Data)

theorem oWF_arParams : oWF (arParams t j d L e) = unary L.oW := by
  simp only [oWF, ap₂_apply, comp_apply, const_apply, pL_arParams, pDm_arParams,
    AnswerReduction.ParRoutine.timesU_apply, length_unary, append_unary, PcpDims.oW]

theorem nInF_arParams : nInF (arParams t j d L e) = unary L.nIn := by
  simp only [nInF, ap₂_apply, comp_apply, const_apply, pL_arParams, pR_arParams,
    oWF_arParams, AnswerReduction.ParRoutine.timesU_apply, length_unary, append_unary,
    PcpDims.nIn]

theorem mF_arParams : mF (arParams t j d L e) = unary L.m := by
  simp only [mF, ap₂_apply, comp_apply, const_apply, pL_arParams, pR_arParams, pS_arParams,
    oWF_arParams, AnswerReduction.ParRoutine.timesU_apply, length_unary, append_unary,
    PcpDims.m, PcpDims.nIn]

theorem rcF_arParams : rcF (arParams t j d L e) = unary (rSlots L).length := by
  simp only [rcF, ap₂_apply, comp_apply, const_apply, pL_arParams, pR_arParams, mF_arParams,
    oWF_arParams, AnswerReduction.ParRoutine.timesU_apply, length_unary, append_unary,
    length_rSlots]
  congr 1
  ring

end ParamValues

/-! ## Atoms -/

section Atoms

variable {J : Type} [SizedEncoding J] (ρ : PolyTimeFun J PrfIn)

/-- The field width, through `ρ`. -/
abbrev jT : PolyTimeFun J Unary := pT.comp (rP.comp ρ)
/-- The window width `ℓ`, through `ρ`. -/
abbrev jL : PolyTimeFun J Unary := pL.comp (rP.comp ρ)
/-- The index width `◇`, through `ρ`. -/
abbrev jDm : PolyTimeFun J Unary := pDm.comp (rP.comp ρ)
/-- The witness index width `r`, through `ρ`. -/
abbrev jR : PolyTimeFun J Unary := pR.comp (rP.comp ρ)
/-- `◇'`, through `ρ`. -/
abbrev jOW : PolyTimeFun J Unary := oWF.comp (rP.comp ρ)
/-- `m`, through `ρ`. -/
abbrev jM : PolyTimeFun J Unary := mF.comp (rP.comp ρ)
/-- `R`, through `ρ`. -/
abbrev jRc : PolyTimeFun J Unary := rcF.comp (rP.comp ρ)

/-- **The point's coordinate at a wire.** -/
def qAt (w : PolyTimeFun J Unary) : PolyTimeFun J BitStr :=
  (headD []).comp (drop.comp ((rPts.comp ρ).pair w))

/-- **The oracle's readable value at a position.** -/
def wAt (w : PolyTimeFun J Unary) : PolyTimeFun J BitStr :=
  windowF.comp ((jT ρ).pair ((mulU.comp (w.pair (jT ρ))).pair (rA.comp ρ)))

variable {ρ} {x : J} {j d : ℕ} {L : PcpDims} {e : Data}

theorem qAt_eq {q : Fin L.m → Fq t ht}
    (hpts : ∀ X : Fin L.m, (rPts (ρ x)).getD X [] = (shoupBinField t ht).toBits (q X))
    {w : PolyTimeFun J Unary} (X : Fin L.m) (hw : w x = unary X) :
    qAt ρ w x = (shoupBinField t ht).toBits (q X) := by
  simp only [qAt, comp_apply, pair_apply, drop_apply, hw, length_unary, headD_apply,
    headD_drop, hpts]

theorem wAt_eq (hP : rP (ρ x) = arParams t j d L e) {w : PolyTimeFun J Unary} {k : ℕ}
    (hw : w x = unary k) :
    wAt ρ w x = (shoupBinField t ht).toBits (elt t ht (rA (ρ x)) (k * t)) := by
  simp only [wAt, comp_apply, pair_apply, hP, pT_arParams, hw, mulU_apply, windowF_apply,
    toBits_elt]

/-- A readable value of the oracle's point answer is its window at the slot's position. -/
theorem vals_eq (aR : BitStr) (s : Slot L) :
    vals t ht j d L aR s = elt t ht aR (idxO s * t) := by
  simp only [vals, cw, ncoef, Nat.mul_one, Nat.add_zero]

end Atoms

/-! ## Wires and positions -/

section Index

variable {J : Type} [SizedEncoding J] (ρ : PolyTimeFun J PrfIn)

/-- A constant in unary. -/
abbrev uc (c : ℕ) : PolyTimeFun J Unary := const (unary c)

/-- `ℓ + 1`, the parity wire of the window `B`. -/
def wB0 : PolyTimeFun J Unary := ap₂ append (jL ρ) (uc 1)
/-- `ℓ + 1 + (ℓ + 1)`, the parity wire of the window `C`. -/
def wC0 : PolyTimeFun J Unary := ap₂ append (wB0 ρ) (wB0 ρ)
/-- The wire of index `i` of `O`. -/
def wVO (i : PolyTimeFun J Unary) : PolyTimeFun J Unary :=
  ap₂ append (ap₂ append (wC0 ρ) (uc 1)) i
/-- The wire of index `i` of the window `A`. -/
def wVA (i : PolyTimeFun J Unary) : PolyTimeFun J Unary := ap₂ append (uc 1) i
/-- The wire of index `i` of the window `B`. -/
def wVB (i : PolyTimeFun J Unary) : PolyTimeFun J Unary := ap₂ append (ap₂ append (wB0 ρ) (uc 1)) i
/-- The wire of index `i` of the `k`-th witness index. -/
def wVW (k : ℕ) (i : PolyTimeFun J Unary) : PolyTimeFun J Unary :=
  ap₂ append (ap₂ append (ap₂ append (wC0 ρ) (ap₂ append (jOW ρ) (uc 1)))
    ((AnswerReduction.ParRoutine.timesU k).comp (jR ρ))) i
/-- The `k`-th sign wire. -/
def wSgn (k : ℕ) : PolyTimeFun J Unary :=
  ap₂ append (ap₂ append (ap₂ append (wC0 ρ) (ap₂ append (jOW ρ) (uc 1)))
    ((AnswerReduction.ParRoutine.timesU 3).comp (jR ρ))) (uc k)

/-- The position of `α_R X`. -/
def pαR (i : PolyTimeFun J Unary) : PolyTimeFun J Unary := ap₂ append (uc 6) i
/-- The position of `β_A i`. -/
def pβA (i : PolyTimeFun J Unary) : PolyTimeFun J Unary := ap₂ append (ap₂ append (uc 6) (jM ρ)) i
/-- The position of `β_B i`. -/
def pβB (i : PolyTimeFun J Unary) : PolyTimeFun J Unary :=
  ap₂ append (ap₂ append (ap₂ append (uc 6) (jM ρ)) (jL ρ)) i
/-- The position of `β_O i`. -/
def pβO (i : PolyTimeFun J Unary) : PolyTimeFun J Unary :=
  ap₂ append (ap₂ append (ap₂ append (ap₂ append (uc 6) (jM ρ)) (jL ρ)) (jL ρ)) i
/-- The position of `β_W k i`. -/
def pβW (k : ℕ) (i : PolyTimeFun J Unary) : PolyTimeFun J Unary :=
  ap₂ append (ap₂ append (ap₂ append (ap₂ append (ap₂ append (ap₂ append (uc 6) (jM ρ)) (jL ρ))
    (jL ρ)) (jOW ρ)) ((AnswerReduction.ParRoutine.timesU k).comp (jR ρ))) i

variable {ρ} {x : J} {j d : ℕ} {L : PcpDims} {e : Data} (hP : rP (ρ x) = arParams t j d L e)
include hP

theorem wB0_eq : wB0 ρ x = unary (L.πB : ℕ) := by
  apply unary_ext; simp [wB0, hP]
theorem wC0_eq : wC0 ρ x = unary (L.πC : ℕ) := by
  apply unary_ext; simp [wC0, wB0_eq hP]
theorem wVO_eq {i : PolyTimeFun J Unary} (a : Fin L.oW) (hi : i x = unary a) :
    wVO ρ i x = unary (L.vO a : ℕ) := by
  apply unary_ext; simp [wVO, wC0_eq hP, hi]; omega
omit hP in
theorem wVA_eq {i : PolyTimeFun J Unary} (a : Fin L.ℓ) (hi : i x = unary a) :
    wVA i x = unary (L.vA a : ℕ) := by
  apply unary_ext; simp [wVA, hi]
theorem wVB_eq {i : PolyTimeFun J Unary} (a : Fin L.ℓ) (hi : i x = unary a) :
    wVB ρ i x = unary (L.vB a : ℕ) := by
  apply unary_ext; simp [wVB, wB0_eq hP, hi]; omega
theorem wVW_eq (k : Fin 3) {i : PolyTimeFun J Unary} (a : Fin L.r) (hi : i x = unary a) :
    wVW ρ k i x = unary (L.vW k a : ℕ) := by
  apply unary_ext
  simp [wVW, wC0_eq hP, hi, hP, oWF_arParams, AnswerReduction.ParRoutine.timesU_apply]; omega
theorem wSgn_eq (k : Fin 6) : wSgn ρ k x = unary (L.sgn k : ℕ) := by
  apply unary_ext
  simp [wSgn, wC0_eq hP, hP, oWF_arParams, AnswerReduction.ParRoutine.timesU_apply]; omega

omit hP in
theorem pαR_eq {i : PolyTimeFun J Unary} (a : Fin L.m) (hi : i x = unary a) :
    pαR i x = unary (idxO (Slot.αR a)) := by
  apply unary_ext; simp [pαR, hi, idxO_αR]
theorem pβA_eq {i : PolyTimeFun J Unary} (a : Fin L.ℓ) (hi : i x = unary a) :
    pβA ρ i x = unary (idxO (Slot.βA a)) := by
  apply unary_ext; simp [pβA, hi, hP, mF_arParams, idxO_βA]; omega
theorem pβB_eq {i : PolyTimeFun J Unary} (a : Fin L.ℓ) (hi : i x = unary a) :
    pβB ρ i x = unary (idxO (Slot.βB a)) := by
  apply unary_ext; simp [pβB, hi, hP, mF_arParams, idxO_βB]; omega
theorem pβO_eq {i : PolyTimeFun J Unary} (a : Fin L.oW) (hi : i x = unary a) :
    pβO ρ i x = unary (idxO (Slot.βO a)) := by
  apply unary_ext; simp [pβO, hi, hP, mF_arParams, idxO_βO]; omega
theorem pβW_eq (k : Fin 3) {i : PolyTimeFun J Unary} (a : Fin L.r) (hi : i x = unary a) :
    pβW ρ k i x = unary (idxO (Slot.βW k a)) := by
  apply unary_ext
  simp [pβW, hi, hP, mF_arParams, oWF_arParams, idxO_βW,
    AnswerReduction.ParRoutine.timesU_apply]; omega

end Index

/-! ## The readable checks -/

section Guard

/-- The identity of the proof check's input. -/
abbrev ι₀ : PolyTimeFun PrfIn PrfIn := PolyTimeFun.id PrfIn
/-- The input, under an index. -/
abbrev ι₁ : PolyTimeFun (Unary × PrfIn) PrfIn := snd

/-- **An assignment check** `g (1 - g) = ∑_{i < k} term i`. -/
def asgF (g : PolyTimeFun PrfIn BitStr) (term : PolyTimeFun (Unary × PrfIn) BitStr)
    (k : PolyTimeFun PrfIn Unary) : PolyTimeFun PrfIn Bool :=
  fEq (fCert (jT ι₀) g) (fSum (jT ι₀) term k)

/-- A term `x_i (1 - x_i) β_i` of an assignment check: the point's coordinate at a wire and the
readable value at a position, both of the index. -/
def termF (wire pos : PolyTimeFun (Unary × PrfIn) Unary) : PolyTimeFun (Unary × PrfIn) BitStr :=
  fMul (jT ι₁) (fCert (jT ι₁) (qAt ι₁ wire)) (wAt ι₁ pos)

/-- The assignment check of `g_A`. -/
def asgAF : PolyTimeFun PrfIn Bool :=
  asgF (wAt ι₀ (uc 0)) (termF (wVA fst) (pβA ι₁ fst)) (jL ι₀)
/-- The assignment check of `g_B`. -/
def asgBF : PolyTimeFun PrfIn Bool :=
  asgF (wAt ι₀ (uc 1)) (termF (wVB ι₁ fst) (pβB ι₁ fst)) (jL ι₀)
/-- The assignment check of `g_O`. -/
def asgOF : PolyTimeFun PrfIn Bool :=
  asgF (wAt ι₀ (uc 2)) (termF (wVO ι₁ fst) (pβO ι₁ fst)) (jOW ι₀)
/-- The assignment check of `g_{W,k}`. -/
def asgWF (k : ℕ) : PolyTimeFun PrfIn Bool :=
  asgF (wAt ι₀ (uc (3 + k))) (termF (wVW ι₁ k fst) (pβW ι₁ k fst)) (jR ι₀)

/-- The circuit polynomial at the point. -/
def circVF : PolyTimeFun PrfIn BitStr :=
  circValF.comp ((jT ι₀).pair ((nInF.comp rP).pair ((pS.comp rP).pair (rPts.pair rG))))

/-- A window literal `p_π w - p_ε`. -/
def litF (π : PolyTimeFun PrfIn Unary) (g k : ℕ) : PolyTimeFun PrfIn BitStr :=
  fAdd (fMul (jT ι₀) (qAt ι₀ π) (wAt ι₀ (uc g))) (qAt ι₀ (wSgn ι₀ k))

/-- A witness literal `w - p_ε`. -/
def witF (k : ℕ) : PolyTimeFun PrfIn BitStr := fAdd (wAt ι₀ (uc (3 + k))) (qAt ι₀ (wSgn ι₀ (3 + k)))

/-- **The formula check.** -/
def formF : PolyTimeFun PrfIn Bool :=
  fEq (fMul (jT ι₀) (fMul (jT ι₀) (fMul (jT ι₀) (fMul (jT ι₀) circVF (litF (uc 0) 0 0))
      (litF (wB0 ι₀) 1 1)) (litF (wC0 ι₀) 2 2))
      (fMul (jT ι₀) (fMul (jT ι₀) (witF 0) (witF 1)) (witF 2)))
    (fSum (jT ι₀) (termF fst (pαR fst)) (jM ι₀))

/-- **The readable checks of the proof check**, as a program. -/
def guardF : PolyTimeFun PrfIn Bool :=
  let w := andF.comp ((asgWF 0).pair (andF.comp ((asgWF 1).pair (asgWF 2))))
  andF.comp (formF.pair (andF.comp (asgAF.pair (andF.comp (asgBF.pair (andF.comp
    (asgOF.pair w)))))))

variable {j d : ℕ} {L : PcpDims} {e : Data} {inp : PrfIn}
  (hP : rP inp = arParams t j d L e) {q : Fin L.m → Fq t ht}
  (hpts : ∀ X : Fin L.m, (rPts inp).getD X [] = (shoupBinField t ht).toBits (q X))
include hP

theorem jT_ι₀ : jT ι₀ inp = unary t := by simp [hP]

omit hP in
theorem asgF_eq (hT : jT ι₀ inp = unary t) {g : PolyTimeFun PrfIn BitStr} {gv : Fq t ht}
    (hg : g inp = (shoupBinField t ht).toBits gv) {term : PolyTimeFun (Unary × PrfIn) BitStr}
    {k : PolyTimeFun PrfIn Unary} {K : ℕ} (hk : k inp = unary K) (x β : Fin K → Fq t ht)
    (hterm : ∀ i : Fin K,
      term (unary i, inp) = (shoupBinField t ht).toBits (x i * (1 - x i) * β i)) :
    asgF g term k inp = decide (gv * (1 - gv) = ∑ i, x i * (1 - x i) * β i) := by
  rw [asgF, fEq_eq (fCert_eq hT hg) (fSum_eq hT hk _ hterm)]

include hpts in
theorem termF_eq {wire pos : PolyTimeFun (Unary × PrfIn) Unary} (i : ℕ) (X : Fin L.m) (k : ℕ)
    (hw : wire (unary i, inp) = unary X) (hp : pos (unary i, inp) = unary k) :
    termF wire pos (unary i, inp) =
      (shoupBinField t ht).toBits (q X * (1 - q X) * elt t ht (rA inp) (k * t)) := by
  have hT : jT ι₁ (unary i, inp) = unary t := by simp [hP]
  exact fMul_eq hT (fCert_eq hT (qAt_eq (ρ := ι₁) (x := (unary i, inp)) hpts X hw))
    (wAt_eq (ρ := ι₁) (x := (unary i, inp)) hP hp)

theorem wAt_slot {s : Slot L} {g : ℕ} (hg : idxO s = g) :
    wAt ι₀ (uc g) inp = (shoupBinField t ht).toBits (vals t ht j d L (rA inp) s) := by
  rw [vals_eq, hg]
  exact wAt_eq (ρ := ι₀) (x := inp) hP rfl

include hpts in
theorem asgAF_eq : asgAF inp = decide (vals t ht j d L (rA inp) .gA *
    (1 - vals t ht j d L (rA inp) .gA) = ∑ i, (q ∘ L.vA) i * (1 - (q ∘ L.vA) i) *
      vals t ht j d L (rA inp) (.βA i)) :=
  asgF_eq (jT_ι₀ hP) (wAt_slot hP idxO_gA) (by simp [hP]) _ _ fun i => by
    rw [termF_eq hP hpts i (L.vA i) (idxO (Slot.βA i)) (wVA_eq i rfl) (pβA_eq (x := (unary i, inp))
      hP i rfl), vals_eq]
    rfl

include hpts in
theorem asgBF_eq : asgBF inp = decide (vals t ht j d L (rA inp) .gB *
    (1 - vals t ht j d L (rA inp) .gB) = ∑ i, (q ∘ L.vB) i * (1 - (q ∘ L.vB) i) *
      vals t ht j d L (rA inp) (.βB i)) :=
  asgF_eq (jT_ι₀ hP) (wAt_slot hP idxO_gB) (by simp [hP]) _ _ fun i => by
    rw [termF_eq hP hpts i (L.vB i) (idxO (Slot.βB i)) (wVB_eq (x := (unary i, inp)) hP i rfl)
      (pβB_eq (x := (unary i, inp)) hP i rfl), vals_eq]
    rfl

include hpts in
theorem asgOF_eq : asgOF inp = decide (vals t ht j d L (rA inp) .gO *
    (1 - vals t ht j d L (rA inp) .gO) = ∑ i, (q ∘ L.vO) i * (1 - (q ∘ L.vO) i) *
      vals t ht j d L (rA inp) (.βO i)) :=
  asgF_eq (jT_ι₀ hP) (wAt_slot hP idxO_gO) (by simp [hP, oWF_arParams]) _ _ fun i => by
    rw [termF_eq hP hpts i (L.vO i) (idxO (Slot.βO i)) (wVO_eq (x := (unary i, inp)) hP i rfl)
      (pβO_eq (x := (unary i, inp)) hP i rfl), vals_eq]
    rfl

include hpts in
theorem asgWF_eq (k : Fin 3) : asgWF k inp = decide (vals t ht j d L (rA inp) (.gW k) *
    (1 - vals t ht j d L (rA inp) (.gW k)) = ∑ i, (q ∘ L.vW k) i * (1 - (q ∘ L.vW k) i) *
      vals t ht j d L (rA inp) (.βW k i)) :=
  asgF_eq (jT_ι₀ hP) (wAt_slot hP (idxO_gW k)) (by simp [hP]) _ _ fun i => by
    rw [termF_eq hP hpts i (L.vW k i) (idxO (Slot.βW k i))
      (wVW_eq (x := (unary i, inp)) hP k i rfl) (pβW_eq (x := (unary i, inp)) hP k i rfl),
      vals_eq]
    rfl

include hpts in
theorem formF_eq (C : Circuit) (hC : C.WellFormed) (hm : C.inputs + C.size = L.m)
    (hin : C.inputs = L.nIn) (hs : C.size = L.s) (hG : rG inp = C.gates) :
    formF inp = decide (eval q (rename (Fin.cast hm) (C.finiteArith (F := Fq t ht))) *
        (q L.πA * vals t ht j d L (rA inp) .gA - q (L.sgn 0)) *
        (q L.πB * vals t ht j d L (rA inp) .gB - q (L.sgn 1)) *
        (q L.πC * vals t ht j d L (rA inp) .gO - q (L.sgn 2)) *
        ∏ k : Fin 3, (vals t ht j d L (rA inp) (.gW k) - q (L.sgn (3 + k.castLE (by omega)))) =
      ∑ X, q X * (1 - q X) * vals t ht j d L (rA inp) (.αR X)) := by
  have hT := jT_ι₀ hP
  have hc : circVF inp = (shoupBinField t ht).toBits
      (eval q (rename (Fin.cast hm) (C.finiteArith (F := Fq t ht)))) := by
    rw [← circValF_eq C hC hm q (rPts inp) hpts]
    simp only [circVF, comp_apply, pair_apply, hP, pT_arParams, nInF_arParams, pS_arParams,
      hin, hs, hG, PolyTimeFun.id_apply]
  have hq : ∀ (π : PolyTimeFun PrfIn Unary) (X : Fin L.m), π inp = unary X →
      qAt ι₀ π inp = (shoupBinField t ht).toBits (q X) := fun π X h =>
    qAt_eq (ρ := ι₀) (x := inp) hpts X h
  have hsg : ∀ k : Fin 6, qAt ι₀ (wSgn ι₀ k) inp = (shoupBinField t ht).toBits (q (L.sgn k)) :=
    fun k => hq _ _ (wSgn_eq (x := inp) hP k)
  have hl : ∀ (π : PolyTimeFun PrfIn Unary) (X : Fin L.m) (s : Slot L) (g : ℕ) (k : Fin 6),
      π inp = unary X → idxO s = g →
      litF π g k inp = (shoupBinField t ht).toBits
        (q X * vals t ht j d L (rA inp) s + q (L.sgn k)) := fun π X s g k h hg =>
    fAdd_eq (fMul_eq hT (hq π X h) (wAt_slot hP hg)) (hsg k)
  have hw : ∀ k : Fin 3, witF k inp = (shoupBinField t ht).toBits
      (vals t ht j d L (rA inp) (.gW k) + q (L.sgn ⟨3 + k, by omega⟩)) := fun k =>
    fAdd_eq (wAt_slot hP (idxO_gW k)) (hsg ⟨3 + k, by omega⟩)
  have hlhs := fMul_eq hT (fMul_eq hT (fMul_eq hT (fMul_eq hT hc
      (hl (uc 0) L.πA .gA 0 0 rfl idxO_gA)) (hl (wB0 ι₀) L.πB .gB 1 1 (wB0_eq hP) idxO_gB))
      (hl (wC0 ι₀) L.πC .gO 2 2 (wC0_eq hP) idxO_gO))
    (fMul_eq hT (fMul_eq hT (hw 0) (hw 1)) (hw 2))
  have hrhs := fSum_eq (uT := jT ι₀) (inp := inp) (f := termF fst (pαR fst)) (n := jM ι₀)
    (k := L.m) hT (by simp [hP, mF_arParams]) (fun X : Fin L.m => q X * (1 - q X) *
      vals t ht j d L (rA inp) (.αR X)) fun X => by
    rw [termF_eq hP hpts X X (idxO (Slot.αR X)) rfl (pαR_eq X rfl), vals_eq]
  rw [formF]
  refine (fEq_eq hlhs hrhs).trans ?_
  rw [Fin.prod_univ_three]
  simp only [CharTwo.sub_eq_add]
  rfl

include hpts in
/-- **The guard program decides the readable checks** of the proof check. -/
theorem guardF_eq (C : Circuit) (hC : C.WellFormed) (hm : C.inputs + C.size = L.m)
    (hin : C.inputs = L.nIn) (hs : C.size = L.s) (hG : rG inp = C.gates) :
    guardF inp = decide (PassesR (rename (Fin.cast hm) (C.finiteArith (F := Fq t ht)))
      (vals t ht j d L (rA inp)) q) := by
  have h0 : asgWF 0 inp = _ := asgWF_eq hP hpts 0
  have h1 : asgWF 1 inp = _ := asgWF_eq hP hpts 1
  have h2 : asgWF 2 inp = _ := asgWF_eq hP hpts 2
  simp only [guardF, comp_apply, pair_apply, andF_apply, formF_eq hP hpts C hC hm hin hs hG,
    asgAF_eq hP hpts, asgBF_eq hP hpts, asgOF_eq hP hpts, h0, h1, h2]
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq, PassesR, FormulaCheckV, AssignCheckV,
    Fin.forall_fin_succ, Function.comp_def, IsEmpty.forall_iff, and_true]
  rfl

end Guard

end MIPRE.Tailored.AnsRed.Typed

end
end

/- MIPRE.Background.Tailored.AnswerReduction.ArLpProofEqs -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The proof check's equations, as programs

Slice P4h of `planning/aldous-lyons-track.md`: the equations the linear values of an oracle's
point answer enter in the proof check (`Typed.proofEqs`): the system check and the three linear
assignment checks, each a field equation in the answer bits whose coefficients are read from the
point and the readable value of `g_O`. Each is computed by `fieldConsF` from a program of its
value at the answer bits (`proofEqsF_eq`); with the guard of `ArLpProof` they are the proof
check's constraints (`proofConsF_eq`).

* `zAt`: the answer bits' field element at a position of the oracle's answer.
* `pLin`, `pαL`, `pβLa`, `pβLb`, `pβL`: the positions of the linear slots, after the readable
  ones (`idxO_gLa` and the rest).
-/

noncomputable section

namespace MIPRE.Tailored.AnsRed.Typed

open Cost Cost.PolyTimeFun MIPRE.CL MIPRE.SAT MIPRE.LowDegree MIPRE.LowDegree.BinaryPolynomial
  MIPRE.Tailored.Intro

variable {t : ℕ} {ht : 1 ≤ t}

/-! ## Positions of the linear slots and cells of an index of `O` -/

section LinIndex

variable {J : Type} [SizedEncoding J] (ρ : PolyTimeFun J PrfIn)

/-- The position `R + c` of the oracle's answer: `c` after the readable slots. -/
def pLin (c : PolyTimeFun J Unary) : PolyTimeFun J Unary := ap₂ append (jRc ρ) c

/-- `5 + ◇'`, the position of `β_{La}` after the readable slots. -/
def lB0 : PolyTimeFun J Unary := ap₂ append (uc 5) (jOW ρ)

/-- The position of `α^L_i`. -/
def pαL (i : PolyTimeFun J Unary) : PolyTimeFun J Unary := pLin ρ (ap₂ append (uc 5) i)

/-- The position of `β_{La, i}`. -/
def pβLa (i : PolyTimeFun J Unary) : PolyTimeFun J Unary := pLin ρ (ap₂ append (lB0 ρ) i)

/-- The position of `β_{Lb, i}`. -/
def pβLb (i : PolyTimeFun J Unary) : PolyTimeFun J Unary :=
  pLin ρ (ap₂ append (ap₂ append (lB0 ρ) (jL ρ)) i)

/-- The position of `β_{L, k, i}`. -/
def pβL (k : ℕ) (i : PolyTimeFun J Unary) : PolyTimeFun J Unary :=
  pLin ρ (ap₂ append (ap₂ append (ap₂ append (ap₂ append (lB0 ρ) (jL ρ)) (jL ρ))
    ((AnswerReduction.ParRoutine.timesU k).comp (jDm ρ))) i)

/-- The cell `ℓ + i` of an index of `O`: of the second linear answer. -/
def cB (i : PolyTimeFun J Unary) : PolyTimeFun J Unary := ap₂ append (jL ρ) i

/-- The cell `2ℓ + k ◇ + i` of an index of `O`: of the `k`-th copy. -/
def cL (k : ℕ) (i : PolyTimeFun J Unary) : PolyTimeFun J Unary :=
  ap₂ append (ap₂ append (ap₂ append (jL ρ) (jL ρ))
    ((AnswerReduction.ParRoutine.timesU k).comp (jDm ρ))) i

/-- The cell `2ℓ + 3◇ + k` of an index of `O`: of the `k`-th sign. -/
def cSgn (k : ℕ) : PolyTimeFun J Unary :=
  ap₂ append (ap₂ append (ap₂ append (jL ρ) (jL ρ))
    ((AnswerReduction.ParRoutine.timesU 3).comp (jDm ρ))) (uc k)

variable {ρ} {x : J} {j d : ℕ} {L : PcpDims} {e : Data} (hP : rP (ρ x) = arParams t j d L e)
include hP

theorem pLin_eq {c : PolyTimeFun J Unary} {k : ℕ} (hc : c x = unary k) :
    pLin ρ c x = unary ((rSlots L).length + k) := by
  apply unary_ext; simp [pLin, hP, rcF_arParams, hc]

theorem pgLa_eq : pLin ρ (uc 0) x = unary (idxO (L := L) .gLa) := by
  rw [pLin_eq hP (k := 0) rfl, idxO_gLa, Nat.add_zero]
theorem pgLb_eq : pLin ρ (uc 1) x = unary (idxO (L := L) .gLb) := by
  rw [pLin_eq hP (k := 1) rfl, idxO_gLb]
theorem pgL_eq (k : Fin 3) : pLin ρ (uc (2 + k)) x = unary (idxO (L := L) (.gL k)) := by
  rw [pLin_eq hP (k := 2 + k) rfl, idxO_gL, Nat.add_assoc]
theorem pαL_eq {i : PolyTimeFun J Unary} (a : Fin L.oW) (hi : i x = unary a) :
    pαL ρ i x = unary (idxO (Slot.αL a)) := by
  apply unary_ext; simp [pαL, pLin, hi, hP, rcF_arParams, idxO_αL]; omega
theorem pβLa_eq {i : PolyTimeFun J Unary} (a : Fin L.ℓ) (hi : i x = unary a) :
    pβLa ρ i x = unary (idxO (Slot.βLa a)) := by
  apply unary_ext; simp [pβLa, pLin, lB0, hi, hP, rcF_arParams, oWF_arParams, idxO_βLa]; omega
theorem pβLb_eq {i : PolyTimeFun J Unary} (a : Fin L.ℓ) (hi : i x = unary a) :
    pβLb ρ i x = unary (idxO (Slot.βLb a)) := by
  apply unary_ext; simp [pβLb, pLin, lB0, hi, hP, rcF_arParams, oWF_arParams, idxO_βLb]; omega
theorem pβL_eq (k : Fin 3) {i : PolyTimeFun J Unary} (a : Fin L.dm) (hi : i x = unary a) :
    pβL ρ k i x = unary (idxO (Slot.βL k a)) := by
  apply unary_ext
  simp [pβL, pLin, lB0, hi, hP, rcF_arParams, oWF_arParams, idxO_βL,
    AnswerReduction.ParRoutine.timesU_apply]; omega

theorem cB_eq {i : PolyTimeFun J Unary} (a : Fin L.ℓ) (hi : i x = unary a) :
    cB ρ i x = unary (L.oB a : ℕ) := by
  apply unary_ext; simp [cB, hi, hP, PcpDims.oB]
theorem cL_eq (k : Fin 3) {i : PolyTimeFun J Unary} (a : Fin L.dm) (hi : i x = unary a) :
    cL ρ k i x = unary (L.oL k a : ℕ) := by
  apply unary_ext
  simp [cL, hi, hP, PcpDims.oL, AnswerReduction.ParRoutine.timesU_apply]; omega
theorem cSgn_eq (k : Fin 6) : cSgn ρ k x = unary (L.oSgn k : ℕ) := by
  apply unary_ext
  simp [cSgn, hP, PcpDims.oSgn, AnswerReduction.ParRoutine.timesU_apply]; omega

end LinIndex

/-! ## The answer bits at a position -/

section ZAt

variable {J : Type} [SizedEncoding J] (ρ : PolyTimeFun J PrfIn) (ζ : PolyTimeFun J BitStr)

/-- **The answer bits' field element at position `w` of the oracle's answer**, at its offset
`o`: the window at `o + w t`. -/
def zAt (w : PolyTimeFun J Unary) : PolyTimeFun J BitStr :=
  windowF.comp ((jT ρ).pair ((ap₂ append (rO.comp ρ) (mulU.comp (w.pair (jT ρ)))).pair ζ))

variable {ρ ζ} {x : J} {j d : ℕ} {L : PcpDims} {e : Data}

theorem zAt_eq (hP : rP (ρ x) = arParams t j d L e) {o : ℕ} (hO : rO (ρ x) = unary o)
    {w : PolyTimeFun J Unary} {k : ℕ} (hw : w x = unary k) {N : ℕ} (hz : (ζ x).length ≤ N) :
    zAt ρ ζ w x =
      (shoupBinField t ht).toBits (fldAt t ht N (o + k * t) (Intro.bitVec N (ζ x))) := by
  simp only [zAt, comp_apply, pair_apply, hP, pT_arParams, ap₂_apply, hO, hw, mulU_apply,
    append_unary, windowF_apply]
  exact window_eq_fldAt (ht := ht) _ hz _

end ZAt

/-! ## The values of the equations -/

/-- The input of an equation's value: the proof check's input and the answer bits. -/
abbrev vρ : PolyTimeFun (PrfIn × BitStr) PrfIn := fst
/-- The answer bits. -/
abbrev vζ : PolyTimeFun (PrfIn × BitStr) BitStr := snd
/-- The proof check's input, under an index. -/
abbrev tρ : PolyTimeFun (Unary × (PrfIn × BitStr)) PrfIn := fst.comp snd
/-- The answer bits, under an index. -/
abbrev tζ : PolyTimeFun (Unary × (PrfIn × BitStr)) BitStr := snd.comp snd

/-- A term `x_w (1 - x_w) v_p` of an equation: the point's coordinate at the wire of the index
and the linear value at the position of the index. -/
def eqTermF (wire pos : PolyTimeFun (Unary × (PrfIn × BitStr)) Unary) :
    PolyTimeFun (Unary × (PrfIn × BitStr)) BitStr :=
  fMul (jT tρ) (fCert (jT tρ) (qAt tρ wire)) (zAt tρ tζ pos)

/-- **The value of an assignment equation** `g (1 - g) - ∑_{i < k} x_{e_i} (1 - x_{e_i}) β_i`,
in characteristic `2` a sum. -/
def asgEqF (g : PolyTimeFun (PrfIn × BitStr) Unary)
    (term : PolyTimeFun (Unary × (PrfIn × BitStr)) BitStr)
    (k : PolyTimeFun (PrfIn × BitStr) Unary) : PolyTimeFun (PrfIn × BitStr) BitStr :=
  fAdd (fCert (jT vρ) (zAt vρ vζ g)) (fSum (jT vρ) term k)

/-- The assignment equation of `g_{La}`. -/
def asgAEqF : PolyTimeFun (PrfIn × BitStr) BitStr :=
  asgEqF (pLin vρ (uc 0)) (eqTermF (wVO tρ fst) (pβLa tρ fst)) (jL vρ)
/-- The assignment equation of `g_{Lb}`. -/
def asgBEqF : PolyTimeFun (PrfIn × BitStr) BitStr :=
  asgEqF (pLin vρ (uc 1)) (eqTermF (wVO tρ (cB tρ fst)) (pβLb tρ fst)) (jL vρ)
/-- The assignment equation of `g_{L,k}`. -/
def asgLEqF (k : ℕ) : PolyTimeFun (PrfIn × BitStr) BitStr :=
  asgEqF (pLin vρ (uc (2 + k))) (eqTermF (wVO tρ (cL tρ k fst)) (pβL tρ k fst)) (jDm vρ)

/-- `w_O x_{σ_k}`, the coefficient of a sign: the readable value of `g_O` times the point's
coordinate at the `k`-th sign of the index of `O`. -/
def sgnCoefF {J : Type} [SizedEncoding J] (ρ : PolyTimeFun J PrfIn) (k : ℕ) :
    PolyTimeFun J BitStr :=
  fMul (jT ρ) (wAt ρ (uc 2)) (qAt ρ (wVO ρ (cSgn ρ k)))

/-- **The value of the system equation**
`∑_{k < 5} w_O x_{σ_k} v_{c_k} - ∑_X x_X (1 - x_X) α^L_X`, the `c_k` being `g_{La}`, `g_{Lb}` and
the three `g_{L,k}`. -/
def sysEqF : PolyTimeFun (PrfIn × BitStr) BitStr :=
  let lin (k : ℕ) := fMul (jT vρ) (sgnCoefF vρ k) (zAt vρ vζ (pLin vρ (uc k)))
  fAdd (fAdd (fAdd (fAdd (fAdd (lin 0) (lin 1)) (lin 2)) (lin 3)) (lin 4))
    (fSum (jT vρ) (eqTermF (wVO tρ fst) (pαL tρ fst)) (jOW vρ))

/-- **The proof check's equations, as constraints**: those of the system equation, then those
of the five assignment equations. -/
def proofEqsF : PolyTimeFun PrfIn (List BitStr) :=
  let cons (val : PolyTimeFun (PrfIn × BitStr) BitStr) (κ : PolyTimeFun PrfIn BitStr) :=
    fieldConsF (jT ι₀) rN val κ
  let z := fZero (jT ι₀)
  ap₂ append (cons sysEqF (sgnCoefF ι₀ 5)) (ap₂ append (cons asgAEqF z) (ap₂ append
    (cons asgBEqF z) (ap₂ append (cons (asgLEqF 0) z) (ap₂ append (cons (asgLEqF 1) z)
      (cons (asgLEqF 2) z)))))

/-! ## Correctness -/

theorem eqsCons_cons {N : ℕ} (a : ((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht)
    (l : List (((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht)) :
    eqsCons t ht (a :: l) = (Intro.fieldChecks t ht a.1 a.2).map LinCheck.toCon ++
      eqsCons t ht l := by
  simp [eqsCons]

/-- The value of an assignment equation's linear map. -/
theorem asg_apply {N : ℕ} {S : Type} (v : S → (Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) (g : S)
    {n : ℕ} (c : Fin n → Fq t ht) (β : Fin n → S) (w : Fin N → ZMod 2) :
    (certLin ∘ₗ v g - ∑ i, mulL (c i) ∘ₗ v (β i)) w =
      v g w * (1 - v g w) + ∑ i, c i * v (β i) w := by
  simp [LinearMap.sub_apply, LinearMap.sum_apply, CharTwo.sub_eq_add]

section Correct

variable {j d : ℕ} {L : PcpDims} {e : Data} {inp : PrfIn} (hP : rP inp = arParams t j d L e)
  {o N : ℕ} (hO : rO inp = unary o) (hN : rN inp = unary N) {q : Fin L.m → Fq t ht}
  (hpts : ∀ X : Fin L.m, (rPts inp).getD X [] = (shoupBinField t ht).toBits (q X))
include hP hO hpts

theorem eqTermF_eq {z : BitStr} (hz : z.length ≤ N)
    {wire pos : PolyTimeFun (Unary × (PrfIn × BitStr)) Unary} (i : ℕ) (X : Fin L.m)
    (hw : wire (unary i, (inp, z)) = unary X) (s : Slot L)
    (hp : pos (unary i, (inp, z)) = unary (idxO s)) :
    eqTermF wire pos (unary i, (inp, z)) =
      (shoupBinField t ht).toBits
        (q X * (1 - q X) * fldAt t ht N (o + idxO s * t) (Intro.bitVec N z)) := by
  have hT : jT tρ (unary i, (inp, z)) = unary t := by simp [hP]
  exact fMul_eq hT (fCert_eq hT (qAt_eq (ρ := tρ) (x := (unary i, (inp, z))) hpts X hw))
    (zAt_eq (ρ := tρ) (ζ := tζ) (x := (unary i, (inp, z))) hP hO hp hz)

theorem asgEqF_eq {z : BitStr} (hz : z.length ≤ N) {g : PolyTimeFun (PrfIn × BitStr) Unary}
    (gs : Slot L) (hg : g (inp, z) = unary (idxO gs))
    {wire pos : PolyTimeFun (Unary × (PrfIn × BitStr)) Unary}
    {k : PolyTimeFun (PrfIn × BitStr) Unary} {n : ℕ} (hk : k (inp, z) = unary n)
    (we : Fin n → Fin L.m) (β : Fin n → Slot L)
    (hw : ∀ i : Fin n, wire (unary i, (inp, z)) = unary (we i))
    (hp : ∀ i : Fin n, pos (unary i, (inp, z)) = unary (idxO (β i))) :
    asgEqF g (eqTermF wire pos) k (inp, z) = (shoupBinField t ht).toBits
      ((certLin ∘ₗ fldAt t ht N (o + idxO gs * t) - ∑ i, mulL (q (we i) * (1 - q (we i))) ∘ₗ
        fldAt t ht N (o + idxO (β i) * t)) (Intro.bitVec N z)) := by
  have hT : jT vρ (inp, z) = unary t := by simp [hP]
  rw [asg_apply (fun s => fldAt t ht N (o + idxO s * t)) gs]
  exact fAdd_eq (fCert_eq hT (zAt_eq (ρ := vρ) (ζ := vζ) (x := (inp, z)) hP hO hg hz))
    (fSum_eq hT hk _ fun i => eqTermF_eq hP hO hpts hz i (we i) (hw i) (β i) (hp i))

theorem sgnCoefF_eq {J : Type} [SizedEncoding J] {ρ : PolyTimeFun J PrfIn} {x : J}
    (hx : ρ x = inp) (k : Fin 6) :
    sgnCoefF ρ k x = (shoupBinField t ht).toBits
      (vals t ht j d L (rA inp) .gO * q (L.vO (L.oSgn k))) := by
  subst hx
  have hT : jT ρ x = unary t := by simp [hP]
  refine fMul_eq hT ?_ (qAt_eq hpts _ (wVO_eq hP _ (cSgn_eq hP k)))
  rw [wAt_eq hP (k := 2) rfl, vals_eq, idxO_gO]

end Correct

section Lins

variable {L : PcpDims}

variable (L) in
/-- **The linear map of an assignment equation** at offset `o` of `N` answer bits: `g (1 - g)`
minus the sum of `x_{e_i} (1 - x_{e_i}) β_i`. -/
def asgLin (N o : ℕ) (q : Fin L.m → Fq t ht) {n : ℕ} (we : Fin n → Fin L.m) (g : Slot L)
    (β : Fin n → Slot L) : (Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht :=
  certLin ∘ₗ fldAt t ht N (o + idxO g * t) -
    ∑ i, mulL (q (we i) * (1 - q (we i))) ∘ₗ fldAt t ht N (o + idxO (β i) * t)

variable (L) in
/-- **The linear map of the system equation** at offset `o` of `N` answer bits. -/
def sysLin (N o : ℕ) (q : Fin L.m → Fq t ht) (wO : Fq t ht) :
    (Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht :=
  let v : Slot L → (Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht := fun s => fldAt t ht N (o + idxO s * t)
  let x := q ∘ L.vO
  mulL (wO * x (L.oSgn 0)) ∘ₗ v .gLa + mulL (wO * x (L.oSgn 1)) ∘ₗ v .gLb +
      ∑ k : Fin 3, mulL (wO * x (L.oSgn (2 + k.castLE (by decide)))) ∘ₗ v (.gL k) -
      ∑ X, mulL (x X * (1 - x X)) ∘ₗ v (.αL X)

/-- **The proof check's equations**, listed. -/
theorem proofEqs_eq (N o : ℕ) (wO : Fq t ht) (q : Fin L.m → Fq t ht) :
    proofEqs L N o wO q = [(sysLin L N o q wO, wO * q (L.vO (L.oSgn 5))),
      (asgLin L N o q (L.vO ∘ L.oA) .gLa Slot.βLa, 0),
      (asgLin L N o q (L.vO ∘ L.oB) .gLb Slot.βLb, 0),
      (asgLin L N o q (L.vO ∘ L.oL 0) (.gL 0) (Slot.βL 0), 0),
      (asgLin L N o q (L.vO ∘ L.oL 1) (.gL 1) (Slot.βL 1), 0),
      (asgLin L N o q (L.vO ∘ L.oL 2) (.gL 2) (Slot.βL 2), 0)] := rfl

end Lins

section Main

variable {j d : ℕ} {L : PcpDims} {e : Data} {inp : PrfIn} (hP : rP inp = arParams t j d L e)
  {o N : ℕ} (hO : rO inp = unary o) (hN : rN inp = unary N) {q : Fin L.m → Fq t ht}
  (hpts : ∀ X : Fin L.m, (rPts inp).getD X [] = (shoupBinField t ht).toBits (q X))
include hP hO hpts

/-- **The system equation's program computes its value.** -/
theorem sysEqF_eq {z : BitStr} (hz : z.length ≤ N) :
    sysEqF (inp, z) = (shoupBinField t ht).toBits
      (sysLin L N o q (vals t ht j d L (rA inp) .gO) (Intro.bitVec N z)) := by
  set wO := vals t ht j d L (rA inp) .gO
  have hT : jT vρ (inp, z) = unary t := by simp [hP]
  have hlin : ∀ (k : Fin 6) (s : Slot L), pLin vρ (uc k) (inp, z) = unary (idxO s) →
      fMul (jT vρ) (sgnCoefF vρ k) (zAt vρ vζ (pLin vρ (uc k))) (inp, z) =
        (shoupBinField t ht).toBits
          (wO * q (L.vO (L.oSgn k)) * fldAt t ht N (o + idxO s * t) (Intro.bitVec N z)) :=
    fun k s hs => fMul_eq hT (sgnCoefF_eq hP hO hpts (x := (inp, z)) rfl k)
      (zAt_eq (ρ := vρ) (ζ := vζ) (x := (inp, z)) hP hO hs hz)
  have hsum := fSum_eq hT (f := eqTermF (wVO tρ fst) (pαL tρ fst)) (n := jOW vρ)
    (k := L.oW) (by simp [hP, oWF_arParams])
    (fun X => q (L.vO X) * (1 - q (L.vO X)) * fldAt t ht N (o + idxO (Slot.αL X) * t)
      (Intro.bitVec N z))
    (fun X => eqTermF_eq hP hO hpts hz X (L.vO X)
      (wVO_eq (ρ := tρ) (x := (unary X, (inp, z))) hP X rfl) (Slot.αL X)
      (pαL_eq (ρ := tρ) (x := (unary X, (inp, z))) hP X rfl))
  have e0 : ((2 : Fin 6) + Fin.castLE (by decide) (0 : Fin 3)) = 2 := by decide
  have e1 : ((2 : Fin 6) + Fin.castLE (by decide) (1 : Fin 3)) = 3 := by decide
  have e2 : ((2 : Fin 6) + Fin.castLE (by decide) (2 : Fin 3)) = 4 := by decide
  refine (fAdd_eq (fAdd_eq (fAdd_eq (fAdd_eq (fAdd_eq (hlin 0 .gLa (pgLa_eq hP))
    (hlin 1 .gLb (pgLb_eq hP))) (hlin 2 (.gL 0) (pgL_eq hP 0))) (hlin 3 (.gL 1) (pgL_eq hP 1)))
    (hlin 4 (.gL 2) (pgL_eq hP 2))) hsum).trans ?_
  congr 1
  simp only [sysLin, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.sum_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, Fin.sum_univ_three, Function.comp_apply,
    e0, e1, e2, CharTwo.sub_eq_add]
  ring

include hN in
/-- **The proof check's equations, as a program.** -/
theorem proofEqsF_eq :
    proofEqsF inp = eqsCons t ht (proofEqs L N o (vals t ht j d L (rA inp) .gO) q) := by
  have hT : jT ι₀ inp = unary t := by simp [hP]
  have hZ : fZero (jT ι₀) inp = (shoupBinField t ht).toBits 0 := fZero_eq (ht := ht) hT
  have hL : ∀ z : BitStr, jL vρ (inp, z) = unary L.ℓ := fun z => by simp [hP]
  have hD : ∀ z : BitStr, jDm vρ (inp, z) = unary L.dm := fun z => by simp [hP]
  have hAk : ∀ k : Fin 3, ∀ z : BitStr, z.length = N → asgLEqF k (inp, z) =
      (shoupBinField t ht).toBits (asgLin L N o q (L.vO ∘ L.oL k) (.gL k) (Slot.βL k)
        (Intro.bitVec N z)) := fun k z hz =>
    asgEqF_eq hP hO hpts hz.le (.gL k) (pgL_eq hP k) (hD z) (L.vO ∘ L.oL k) (Slot.βL k)
      (fun i => wVO_eq (ρ := tρ) (x := (unary i, (inp, z))) hP _
        (cL_eq (ρ := tρ) (x := (unary i, (inp, z))) hP k i rfl))
      (fun i => pβL_eq (ρ := tρ) (x := (unary i, (inp, z))) hP k i rfl)
  rw [proofEqs_eq]
  simp only [eqsCons_cons, proofEqsF, ap₂_apply, append_apply]
  have h0 : eqsCons t ht ([] : List (((Fin N → ZMod 2) →ₗ[ZMod 2] Fq t ht) × Fq t ht)) = [] :=
    rfl
  rw [h0, List.append_nil]
  congr 1
  · exact fieldConsF_eq _ _ _ _ hT hN _ _ (fun z hz => sysEqF_eq hP hO hpts hz.le)
      (sgnCoefF_eq hP hO hpts (x := inp) rfl 5)
  congr 1
  · exact fieldConsF_eq _ _ _ _ hT hN _ _ (fun z hz => asgEqF_eq hP hO hpts hz.le .gLa
      (pgLa_eq hP) (hL z) (L.vO ∘ L.oA) Slot.βLa
      (fun i => wVO_eq (ρ := tρ) (x := (unary i, (inp, z))) hP (L.oA i) rfl)
      (fun i => pβLa_eq (ρ := tρ) (x := (unary i, (inp, z))) hP i rfl)) hZ
  congr 1
  · exact fieldConsF_eq _ _ _ _ hT hN _ _ (fun z hz => asgEqF_eq hP hO hpts hz.le .gLb
      (pgLb_eq hP) (hL z) (L.vO ∘ L.oB) Slot.βLb
      (fun i => wVO_eq (ρ := tρ) (x := (unary i, (inp, z))) hP _
        (cB_eq (ρ := tρ) (x := (unary i, (inp, z))) hP i rfl))
      (fun i => pβLb_eq (ρ := tρ) (x := (unary i, (inp, z))) hP i rfl)) hZ
  congr 1
  · exact fieldConsF_eq _ _ _ _ hT hN _ _ (hAk 0) hZ
  congr 1
  · exact fieldConsF_eq _ _ _ _ hT hN _ _ (hAk 1) hZ
  · exact fieldConsF_eq _ _ _ _ hT hN _ _ (hAk 2) hZ

/-- **The proof check, as a program**: the readable checks as a guard, then the equations. -/
def proofConsF : PolyTimeFun PrfIn (List BitStr) :=
  ap₂ append (guardConsF.comp (guardF.pair rN)) proofEqsF

include hN in
/-- **The proof check's program computes `proofCons`**, at the oracle's point answer at offset `o`
of `N` answer bits, for a well-formed circuit with the PCP's numbers of inputs and gates. -/
theorem proofConsF_eq (C : Circuit) (hC : C.WellFormed) (hm : C.inputs + C.size = L.m)
    (hin : C.inputs = L.nIn) (hs : C.size = L.s) (hG : rG inp = C.gates) {hLM : L.m ≤ 2 ^ j}
    {p : Fin (2 ^ j) → Fq t ht} (hq : ptm L hLM p = q) :
    proofConsF inp = proofCons j d L hLM N o
      (MvPolynomial.rename (Fin.cast hm) (C.finiteArith (F := Fq t ht))) p (rA inp) := by
  subst hq
  simp only [proofConsF, ap₂_apply, append_apply, comp_apply, pair_apply, guardConsF_apply, hN,
    length_unary, proofCons]
  rw [guardF_eq hP hpts C hC hm hin hs hG, proofEqsF_eq hP hO hN hpts]

end Main

end MIPRE.Tailored.AnsRed.Typed

end
end


