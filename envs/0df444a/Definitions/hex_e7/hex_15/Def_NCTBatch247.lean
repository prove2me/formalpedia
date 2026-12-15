-- Prove2me | Definitions.hex_e7.hex_15.Def_NCTBatch247
-- name    : NCTBatch247
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:02:43.516326+00:00
-- url     : https://prove2.me/theorems/e7153013-a7db-5d71-9b3d-b0a4e26221e6
-- title:
--   Completeness on the edges of the introspection game
-- statement:
--   The honest signed permutation strategy passes the checks on the support of each edge family. The length calculator identifies the answer registers needed by those checks.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/Intro/LpIntroCons.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.Intro.Complete, MIPRE.Background.Tailored.Intro.LenIntro, MIPRE.Background.Tailored.Intro.Budget, MIPRE.Background.Tailored.Intro.Output.

import Definitions.hex_d5.hex_aa.Def_NCTBatch243
import Definitions.hex_af.hex_2b.Def_NCTBatch158
import Definitions.hex_f3.hex_67.Def_NCTBatch239
import Definitions.hex_1d.hex_af.Def_NCTBatch244
import Definitions.hex_8b.hex_91.Def_NCTBatch198
import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_89.hex_e5.Def_NCTBatch218
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_64.hex_48.Def_NCTBatch061
import Definitions.hex_be.hex_9f.Def_NCTBatch240
import Definitions.hex_2b.hex_bb.Def_NCTBatch169
import Definitions.hex_86.hex_3b.Def_NCTBatch162
import Definitions.hex_d4.hex_fc.Def_NCTBatch142
import Definitions.hex_46.hex_c5.Def_NCTBatch233
import Definitions.hex_75.hex_95.Def_NCTBatch124

/- MIPRE.Background.Tailored.Intro.Complete -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Completeness of the tailored presentation of the introspection verifier, on the edges

The honest answers of the introspection verifier are byte strings in the canonical format of
their label (`Layout.OkLayout`). The tailored presentation encodes them by the padded layout
(`Layout.enc`), and the parsed answer the constraints read off the encoding is the kernel's
decoding of the bytes (`parsedT_enc`). So on every edge, when the kernel accepts two such byte
answers whose encodings satisfy the readable conditions, the typed tailored data accepts the two
encodings (`tdata_complete`): the kernel's soundness (`DecisionKernel.program_sound`) gives its
semantic check on the decoded answers, which are the parsed encodings, and `Typed.consL_iff`
turns that into the constraints.
-/

namespace MIPRE.Tailored.Intro.Complete

open Cost CL MIPRE.SAT MIPRE.Introspection MIPRE.QLD SourceCompiler PauliSamplerParameters
open DecisionCompiler Typed AnswerParser Classical

/-! ## The parsed encoding -/

theorem win_left {u v : BitStr} {m : ℕ} (h : u.length = m) : win (u ++ v) 0 m = u := by
  simp [win, ← h]

theorem win_right {u v : BitStr} {o m : ℕ} (h : u.length = o) : win (u ++ v) o m = v.take m := by
  simp [win, ← h]

theorem take_pad_le {R : ℕ} {l : BitStr} {m : ℕ} (hm : l.length = m) (rest : BitStr) :
    (pad R l ++ rest).take m = l := by
  rw [List.take_append_of_le_length (by simp [pad]; omega), pad, List.take_left' hm]

variable (k : ℕ) (hk : 1 ≤ k) [NeZero k] (j R : ℕ) {n : ℕ} (T : TailoredVerifier 7)
  (V : Verifier 7) (hs : V.sampler.dim (2 ^ n) ≤ 2 ^ 2 ^ j * k)

/-- The layout's encoding at the instance's parameters. -/
noncomputable abbrev encL (u : DecisionKernel.Label) (bs : BitStr) : BitStr :=
  enc (Q k j) R (sR k j T V hs) u bs

/-- The layout's well-formedness at the instance's parameters. -/
abbrev OkL (u : DecisionKernel.Label) (bs : BitStr) : Prop :=
  OkLayout (Q k j) R (pauliLen (2 ^ j) k) (sR k j T V hs) (sL k j T V hs) u bs

omit [NeZero k] in
variable {k hk j R T V hs} in
/-- **The parsed encoding is the kernel's decoding.** -/
theorem parsedT_enc {u : DecisionKernel.Label} {bs : BitStr} (h : OkL k j R T V hs u bs) :
    parsedT k hk j R T V hs u (encL k j R T V hs u bs) =
      DecisionKernel.Answer.decode (shoupBinField k hk) (2 ^ j) (Q k j) R u bs := by
  rcases u with p | ⟨t, w⟩
  · rfl
  · cases t with
    | introspect =>
      obtain ⟨y, α, rfl, hy, h1, h2, h3⟩ := h
      rw [encL, enc_pair (Or.inl rfl) hy]
      have hr : (α.take (sR k j T V hs (.introspect, w) y)).length =
          sR k j T V hs (.introspect, w) y := by simp; omega
      have hl : (α.drop (sR k j T V hs (.introspect, w) y)).length =
          sL k j T V hs (.introspect, w) y := by simp; omega
      have hpl : (pad R (α.take (sR k j T V hs (.introspect, w) y))).length = R :=
        length_pad (by omega)
      have hy0 : win (y ++ pad R (α.take (sR k j T V hs (.introspect, w) y)) ++
          pad R (α.drop (sR k j T V hs (.introspect, w) y))) 0 (Q k j) = y := by
        rw [List.append_assoc, win_left hy]
      simp only [parsedT, parsed, reg, srcAns, srcOffL, hy0]
      rw [List.append_assoc, win_right hy, take_pad_le hr,
        show Q k j + R = y.length + (pad R (α.take (sR k j T V hs (.introspect, w) y))).length by
          rw [hy, hpl], ← List.append_assoc, win_right (by simp), pad,
        List.take_left' hl, List.take_append_drop]
      simp [DecisionKernel.Answer.decode, AuxiliaryAnswer.decode, pairParts_pairBits _ y α hy,
        ParsedAnswer.mapAnswer, ParsedAnswer.mapPauli]
    | sample =>
      obtain ⟨y, α, rfl, hy, h1, h2, h3⟩ := h
      rw [encL, enc_pair (Or.inr rfl) hy]
      have hr : (α.take (sR k j T V hs (.sample, w) y)).length =
          sR k j T V hs (.sample, w) y := by simp; omega
      have hl : (α.drop (sR k j T V hs (.sample, w) y)).length =
          sL k j T V hs (.sample, w) y := by simp; omega
      have hpl : (pad R (α.take (sR k j T V hs (.sample, w) y))).length = R :=
        length_pad (by omega)
      have hy0 : win (y ++ pad R (α.take (sR k j T V hs (.sample, w) y)) ++
          pad R (α.drop (sR k j T V hs (.sample, w) y))) 0 (Q k j) = y := by
        rw [List.append_assoc, win_left hy]
      simp only [parsedT, parsed, reg, srcAns, srcOffL, hy0]
      rw [List.append_assoc, win_right hy, take_pad_le hr,
        show Q k j + R = y.length + (pad R (α.take (sR k j T V hs (.sample, w) y))).length by
          rw [hy, hpl], ← List.append_assoc, win_right (by simp), pad,
        List.take_left' hl, List.take_append_drop]
      simp [DecisionKernel.Answer.decode, AuxiliaryAnswer.decode, pairParts_pairBits _ y α hy,
        ParsedAnswer.mapAnswer, ParsedAnswer.mapPauli]
    | read =>
      obtain ⟨y, yp, α, rfl, hy, hyp, h1, h2, h3⟩ := h
      have he : encL k j R T V hs (.inr (.read, w)) (tripleBits y yp α) =
          y ++ (pad R (α.take (sR k j T V hs (.read, w) y)) ++
            (yp ++ pad R (α.drop (sR k j T V hs (.read, w) y)))) := by
        simp [encL, enc, tripleParts_tripleBits _ y yp α hy hyp]
      rw [he]
      have hr : (α.take (sR k j T V hs (.read, w) y)).length =
          sR k j T V hs (.read, w) y := by simp; omega
      have hl : (α.drop (sR k j T V hs (.read, w) y)).length =
          sL k j T V hs (.read, w) y := by simp; omega
      have hpl : (pad R (α.take (sR k j T V hs (.read, w) y))).length = R :=
        length_pad (by omega)
      have hy0 : win (y ++ (pad R (α.take (sR k j T V hs (.read, w) y)) ++
          (yp ++ pad R (α.drop (sR k j T V hs (.read, w) y))))) 0 (Q k j) = y := win_left hy
      simp only [parsedT, parsed, reg, srcAns, srcOffL, hy0]
      set p1 := pad R (α.take (sR k j T V hs (.read, w) y))
      set p2 := pad R (α.drop (sR k j T V hs (.read, w) y))
      have w1 : win (y ++ (p1 ++ (yp ++ p2))) (Q k j) (sR k j T V hs (.read, w) y) =
          α.take (sR k j T V hs (.read, w) y) := by
        rw [win_right hy, take_pad_le hr]
      have w2 : win (y ++ (p1 ++ (yp ++ p2))) (Q k j + R) (Q k j) = yp := by
        rw [show y ++ (p1 ++ (yp ++ p2)) = (y ++ p1) ++ (yp ++ p2) by simp,
          win_right (by simp [hy, hpl]), List.take_left' hyp]
      have w3 : win (y ++ (p1 ++ (yp ++ p2))) (2 * Q k j + R) (sL k j T V hs (.read, w) y) =
          α.drop (sR k j T V hs (.read, w) y) := by
        rw [show y ++ (p1 ++ (yp ++ p2)) = (y ++ p1 ++ yp) ++ p2 by simp,
          win_right (by simp [hy, hpl, hyp]; ring), ← List.append_nil p2, take_pad_le hl]
      rw [w1, w2, w3, List.take_append_drop]
      simp [DecisionKernel.Answer.decode, AuxiliaryAnswer.decode,
        tripleParts_tripleBits _ y yp α hy hyp, ParsedAnswer.mapAnswer, ParsedAnswer.mapPauli]
    | hide i =>
      obtain ⟨y, yp, x, rfl, hy, hyp, hx⟩ := h
      have he : encL k j R T V hs (.inr (.hide i, w)) (tripleBits y yp x) = y ++ (yp ++ x) := by
        simp [encL, enc, tripleParts_tripleBits _ y yp x hy hyp]
      rw [he]
      simp only [parsedT, parsed, reg]
      rw [win_left hy, win_right hy, List.take_left' hyp,
        show 2 * Q k j = (y ++ yp).length by simp [hy, hyp]; ring, ← List.append_assoc,
        win_right rfl, List.take_of_length_le hx.le]
      simp [DecisionKernel.Answer.decode, AuxiliaryAnswer.decode,
        tripleParts_tripleBits _ y yp x hy hyp, ParsedAnswer.mapAnswer, ParsedAnswer.mapPauli]

omit [NeZero k] in
variable {k j R T V hs} in
/-- Well-formed answers encode to the label's length. -/
theorem length_encL {u : DecisionKernel.Label} {bs : BitStr} (h : OkL k j R T V hs u bs) :
    (encL k j R T V hs u bs).length = Typed.len k j R u := by
  rw [encL, length_enc_of_ok (pread := pauliRead) h]
  rcases u with p | ⟨t, w⟩
  · simp only [Intro.lenR, Intro.lenL, Typed.len]
    split_ifs <;> simp
  · cases t <;> simp [Intro.lenR, Intro.lenL, Typed.len, auxLen] <;> ring

/-! ## The edges -/

variable (c : ℕ) (hc : 1 ≤ c) (hc2 : 2 ≤ c) (he : Even c) (lam : ℕ)
  (kg : ∀ S : Finset (Fin (registerBits c lam n)), CL.RegLinear 𝔽₂ S →
    List (Fin (registerBits c lam n) → 𝔽₂))

/-- The encoding of a byte answer at a typed question. -/
noncomputable def encT (hs : V.sampler.dim (2 ^ n) ≤ registerBits c lam n)
    (q : CL.Detyping.Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)))
    (a : Verifier.Answers (outerBound c lam n)) : BitStr :=
  encL (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) T V hs q.1 a.1

/-- The encodable byte answers at a typed question: well formed, with the readable conditions
at their encoding. -/
def okT (hs : V.sampler.dim (2 ^ n) ≤ registerBits c lam n)
    (q : CL.Detyping.Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)))
    (a : Verifier.Answers (outerBound c lam n)) : Prop :=
  OkL (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) T V hs q.1 a.1 ∧
    readOK (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) T V hs q.1
      (encT T V c lam hs q a)

set_option maxRecDepth 4096 in
variable {T V c hc he lam kg} in
include hc2 in
/-- **Completeness on the edges**: when the reference verifier's typed predicate accepts two
encodable byte answers, the typed tailored data accepts their encodings. -/
theorem tdata_complete {hs : V.sampler.dim (2 ^ n) ≤ registerBits c lam n}
    (hkg : KerGens (registerBits c lam n) kg) (hacc : AcceptsAsInput T V n)
    (U : ClockedUniversalMachine) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (u v : CL.Detyping.Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)))
    (a b : Verifier.Answers (outerBound c lam n)) (ha : okT T V c lam hs u a)
    (hb : okT T V c lam hs v b)
    (h : rawPredicate c hc he U (V.sampler.prog, V.decider.prog) lam n u v a b = true) :
    (Sound.tdata c hc he lam n T V hs kg).Accepts u v (encT T V c lam hs u a)
      (encT T V c lam hs v b) := by
  change (rawGame c hc he U (V.sampler.prog, V.decider.prog) lam n).D u v a b = true at h
  rw [raw_accepts_iff c hc he U V hV] at h
  have hR := originalBound_three_le_registerBits hc2 lam n
  rw [originalBound_eq] at hR h
  have hchk := DecisionKernel.program_sound U V hV hn (fieldBits c lam n) (fieldBits_pos c lam n)
    (fieldBits_odd he lam n) (selectorBits c lam n) (selectorBits_le_fieldBits hc lam n)
    (CanonicalGame.divides c hc lam n) hs (four_le_registerBits hc2 lam n) hR u.1 v.1
    (toBits u.2) (toBits v.2) a.1 b.1 h
  rw [← parsedT_enc ha.1, ← parsedT_enc hb.1] at hchk
  have hla := length_encL ha.1
  have hlb := length_encL hb.1
  refine ⟨?_, ?_, (consL_iff hkg hacc u.1 v.1 (toBits u.2) (toBits v.2) _ _ hla hlb).2
    ⟨ha.2, hb.2, hchk⟩⟩
  · rw [encT, hla]; exact (Nat.add_sub_cancel' (Sound.lenR_le_len _ _ _ _)).symm
  · rw [encT, hlb]; exact (Nat.add_sub_cancel' (Sound.lenR_le_len _ _ _ _)).symm

set_option maxRecDepth 4096 in
variable {T V c hc he lam kg} in
include hc2 in
/-- **Completeness of the presentation**: a perfect PCC strategy of the reference verifier's
typed game that charges only encodable answers, whose bit observables along the encoding are
signed permutations, diagonal at the readable bits, gives a perfect ZPC strategy of the doubled
detyped tailored game. -/
theorem hasPerfectZPC_tpresented {hs : V.sampler.dim (2 ^ n) ≤ registerBits c lam n}
    (hkg : KerGens (registerBits c lam n) kg) (hacc : AcceptsAsInput T V n)
    (U : ClockedUniversalMachine) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (R : SyncStrategy (rawGame c hc he U (V.sampler.prog, V.decider.prog) lam n).doubled)
    (hR : R.IsPCC) (hval : R.value = 1)
    (hsupp : ∀ q a, ¬okT T V c lam hs q.2 a → R.P.M q a = 0)
    (hperm : ∀ q (i : ℕ), IsSignedPerm
      (pvmObs (R.P.M q) fun a => bitSign ((encT T V c lam hs q.2 a).getD i false)))
    (hdiag : ∀ q (i : ℕ), i < (Sound.tdata c hc he lam n T V hs kg).lenR q.2.1 →
      (pvmObs (R.P.M q) fun a => bitSign ((encT T V c lam hs q.2 a).getD i false)).IsDiag) :
    (presented graph (Sound.H c hc he lam n U V)
      (Sound.tdata c hc he lam n T V hs kg)).doubled.HasPerfectZPC :=
  hasPerfectZPC_presented_typed graph (TypeGraph.symmetric QLD.adj (.pauli .X) (.pauli .Z))
    (TypeGraph.edges_nonempty QLD.adj (.pauli .X) (.pauli .Z) 7)
    (CL.Detyping.DeciderProgram.sourceFamily (extendedSampler c hc he lam) n)
    (fun w t => (extendedSampler c hc he lam).cl_exactlyOn n (Player.ofBool w) t) (by decide)
    (rawPredicate c hc he U (V.sampler.prog, V.decider.prog) lam n)
    (Sound.tdata c hc he lam n T V hs kg) (encT T V c lam hs) (okT T V c lam hs) ⟨[], by simp⟩
    (fun u a ha => (length_encL ha.1).trans (Nat.add_sub_cancel' (Sound.lenR_le_len _ _ _ _)).symm)
    (fun u v a b _ ha hb h => tdata_complete hc2 hkg hacc U hV hn u v a b ha hb h)
    R hR hval hsupp hperm hdiag

end MIPRE.Tailored.Intro.Complete

end

/- MIPRE.Background.Tailored.Intro.LenIntro -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/









section

/-!
# The answer-length calculator of the introspection verifier

Issue #281 (Phase 3 of `planning/aldous-lyons-track.md`): the answer-length calculator
`L^intro_λ` of the tailored presentation of `Introspection.seven`. It depends on `λ` only, not on
the input verifier: the lengths of the presented game at a question are those of the label its
graph view decodes to (`TypedData.detype`), and the typed lengths (`Typed.lenR`, `Typed.len`) are
functions of the parameters `k = fieldBits c λ n`, `j = selectorBits c λ n` and
`R = (2^n)^λ` alone.

On `(n, x, κ)`, for `λ ≥ 1` and `n ≥ 1`, the program

1. computes the binary pair `(Q, R)` (`SourceCompiler.boundsProg`) and puts it in unary;
2. computes the unary parameters `(k, j, m = 2^j)` (`PauliSamplerParameters.prog`);
3. reads the graph view of `x` (its first `graphDim Label` bits), decodes it to a label by a
   finite table (`finiteFunction`, the router's own device), together with `κ`, into the five
   coefficients of the length as a combination of `k`, `m k`, `Q`, `R` and `1` (`coef`), zero
   when the view does not decode;
4. outputs the combination in unary (`linF`).

At `λ = 0` it is the empty program, and at `n = 0` it inspects the index in place and outputs
`nil`: both output length `0` within constant time, which the budget `Introspection.budget`,
constant in the index there, requires.

* `lenIntroC c λ`, `lenIntroProgC c`: the calculator and its program from `λ`, in polynomial time.
* `lenIntroC_lenIs`: what it outputs on every bit string; `lenIntroC_lenIs_question`: at a detyped
  question of the reference verifier, the presented lengths (`introLenR`, `introLenL`).
* `lenIntroC_budget`: one constant `C` with the calculator within `2^{(λn + 1)^C}` at degree `C`
  on every input, malformed included, and its lengths at most `2^{(λn + 1)^C}`: the cost is a
  polynomial in `2^{(2c + 2)(λn + 2)} + |d|` (`costF`), the parameters being at most the former
  (`params_le_scale`). `lenIntroC_lenTotal`: it halts everywhere.
* `lenIntro`, `lenIntroProg`, `lenIntro_lenIs`, `lenIntro_budget`: the same at `sevenConstant`, the
  fields `len`, `lenProg`, `lenProg_eq`, `len_total` and the `len` parts of `within` of
  `TailoredIntrospection`.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.LenIntro

open Cost Cost.Data Cost.Prog Cost.PolyTimeFun CL CL.Detyping CL.Detyping.Program
open MIPRE.Introspection MIPRE.QLD MIPRE.QLD.PauliAnswerProgram Calls

/-- The labels of the introspection verifier's detyping. -/
abbrev Label := Introspection.DecisionKernel.Label

/-- The type graph of the introspection verifier's detyping. -/
abbrev E : Label → Label → Prop := DecisionCompiler.graph

/-! ## The lengths -/

/-- The field width `k = fieldBits c λ n`. -/
abbrev kOf (c lam n : ℕ) : ℕ := SourceCompiler.fieldBits c lam n

/-- The selector width `j = selectorBits c λ n`. -/
abbrev jOf (c lam n : ℕ) : ℕ := PauliSamplerParameters.selectorBits c lam n

/-- The readable length of a label at `(c, λ, n)`: `Typed.lenR` at `k = fieldBits c λ n`,
`j = selectorBits c λ n`, `R = (2^n)^λ`. -/
def introLenR (c lam n : ℕ) : Label → ℕ :=
  Typed.lenR (kOf c lam n) (jOf c lam n) ((2 ^ n) ^ lam)

/-- The linear length of a label at `(c, λ, n)`: `Typed.len - Typed.lenR`. -/
def introLenL (c lam n : ℕ) (t : Label) : ℕ :=
  Typed.len (kOf c lam n) (jOf c lam n) ((2 ^ n) ^ lam) t -
    Typed.lenR (kOf c lam n) (jOf c lam n) ((2 ^ n) ^ lam) t

/-- The length of kind `κ`: readable for `false`, linear for `true`. -/
def introLen (c lam n : ℕ) (κ : Bool) : Label → ℕ :=
  if κ then introLenL c lam n else introLenR c lam n

/-! ## The lengths as combinations of the parameters -/

/-- The five coefficients of a length, on `k`, `m k`, `Q`, `R` and `1`. -/
abbrev Coef := ℕ × ℕ × ℕ × ℕ × ℕ

/-- The combination of the coefficients. -/
def lin (v : Coef) (k m Q R : ℕ) : ℕ :=
  v.1 * k + v.2.1 * (m * k) + v.2.2.1 * Q + v.2.2.2.1 * R + v.2.2.2.2

/-- The coefficients of the length of kind `κ` at a label. -/
def coef : Label → Bool → Coef
  | .inl (.pauli .Z), false => (0, 0, 1, 0, 0)
  | .inl _, false => (0, 0, 0, 0, 0)
  | .inr (.hide _, _), false => (0, 0, 1, 0, 0)
  | .inr _, false => (0, 0, 1, 1, 0)
  | .inl (.pauli .Z), true => (0, 0, 0, 0, 0)
  | .inl (.pauli .X), true => (0, 0, 1, 0, 0)
  | .inl (.point _), true => (1, 0, 0, 0, 0)
  | .inl (.aline _), true => (2, 0, 0, 0, 0)
  | .inl (.dline _), true => (1, 1, 0, 0, 0)
  | .inl (.pairB _), true => (0, 0, 0, 0, 1)
  | .inl (.var _), true => (0, 0, 0, 0, 1)
  | .inl .pair, true => (0, 0, 0, 0, 2)
  | .inl (.con _), true => (0, 0, 0, 0, 3)
  | .inr (.introspect, _), true => (0, 0, 0, 1, 0)
  | .inr (.sample, _), true => (0, 0, 0, 1, 0)
  | .inr (.read, _), true => (0, 0, 1, 1, 0)
  | .inr (.hide _, _), true => (0, 0, 2, 0, 0)

/-- **The typed lengths are the combinations of the coefficients**, at `m = 2^j` and
`Q = 2^m k`. -/
theorem lin_coef (k j R : ℕ) (t : Label) (κ : Bool) :
    lin (coef t κ) k (2 ^ j) (2 ^ 2 ^ j * k) R =
      if κ then Typed.len k j R t - Typed.lenR k j R t else Typed.lenR k j R t := by
  rcases t with p | ⟨t, w⟩
  · cases κ <;> cases p <;>
      first
      | (rename_i W; cases W) <;>
          simp [coef, lin, Typed.lenR, Typed.len, PauliCons.pauliLenR, pauliLen, pauliRead,
            count, width] <;> ring
      | simp [coef, lin, Typed.lenR, Typed.len, PauliCons.pauliLenR, pauliLen, pauliRead,
            count, width]
  · cases κ <;> cases t <;>
      simp [coef, lin, Typed.lenR, Typed.len, auxLenR, auxLen, Typed.Q] <;> omega

/-! ## The decoding of a question -/

/-- The number of bits of a graph view. -/
abbrev gd : ℕ := graphDim Label

/-- The coefficients at a graph view and a kind: those of the label it decodes to, zero when it
does not decode. -/
def coefAt (g : Graph.Coord Label → 𝔽₂) (κ : Bool) : Coef :=
  ((decodeView E g).map fun p => coef p.2 κ).getD (0, 0, 0, 0, 0)

/-- Coefficients in unary. -/
abbrev UCoef := Unary × Unary × Unary × Unary × Unary

/-- A coefficient vector in unary. -/
def ucoef (v : Coef) : UCoef :=
  (unary v.1, unary v.2.1, unary v.2.2.1, unary v.2.2.2.1, unary v.2.2.2.2)

/-- The finite table: from the bits of a graph view and a kind, the coefficients. -/
def tab (p : (Fin gd → 𝔽₂) × Bool) : UCoef :=
  ucoef (coefAt (pull graphEquiv.toEmbedding p.1) p.2)

/-- The combination of unary coefficients with the unary parameters `(k, m, Q, R)`. -/
def linF : PolyTimeFun (UCoef × (Unary × Unary × Unary × Unary)) Unary :=
  let a := fst.comp fst
  let b := fst.comp (snd.comp fst)
  let cq := fst.comp (snd.comp (snd.comp fst))
  let dr := fst.comp (snd.comp (snd.comp (snd.comp fst)))
  let e := snd.comp (snd.comp (snd.comp (snd.comp fst)))
  let k := fst.comp snd
  let m := fst.comp (snd.comp snd)
  let Q := fst.comp (snd.comp (snd.comp snd))
  let R := snd.comp (snd.comp (snd.comp snd))
  ap₂ append (ap₂ append (ap₂ append (ap₂ append (ap₂ productUnary a k)
    (ap₂ productUnary b (ap₂ productUnary m k))) (ap₂ productUnary cq Q))
    (ap₂ productUnary dr R)) e

theorem length_linF (v : Coef) (k m Q R : ℕ) :
    (linF (ucoef v, (unary k, unary m, unary Q, unary R))).length = lin v k m Q R := by
  simp [linF, ucoef, lin, productUnary_length]
  ring

/-! ## The stages -/

/-- The input of the core: `(λ, n, d)`. -/
abbrev In0 := ℕ × ℕ × Data

/-- Stage 1: keep `(d, (λ, n))`, and pass `(λ, n)` to the bounds program. -/
def g1 : PolyTimeFun In0 ((Data × (ℕ × ℕ)) × (ℕ × ℕ)) :=
  ((snd.comp snd).pair (fst.pair (fst.comp snd))).pair (fst.pair (fst.comp snd))

@[simp] theorem g1_apply (a : In0) : g1 a = ((a.2.2, (a.1, a.2.1)), (a.1, a.2.1)) := rfl

/-- Stage 4: keep `(d, (Q, R))` in unary, and pass `(λ, n)` to the parameters program. -/
def g4 : PolyTimeFun ((Data × (ℕ × ℕ)) × (Unary × Unary)) ((Data × (Unary × Unary)) × (ℕ × ℕ)) :=
  ((fst.comp fst).pair snd).pair (snd.comp fst)

@[simp] theorem g4_apply (a : (Data × (ℕ × ℕ)) × (Unary × Unary)) :
    g4 a = ((a.1.1, a.2), a.1.2) := rfl

/-- The question bits read off `d = (x, κ)`. -/
def readX : PolyTimeFun Data BitStr := readBits.comp treeHead

/-- The kind read off `d = (x, κ)`. -/
def readK : PolyTimeFun Data Bool := rawTruthProg.comp treeTail

theorem readX_encode (x : BitStr) (κ : Bool) : readX (encode (x, κ)) = x := by
  simp [readX, encode_prod, readBits_encode]

theorem readK_encode (x : BitStr) (κ : Bool) : readK (encode (x, κ)) = κ := by
  simp only [readK, encode_prod, comp_apply, treeTail_cons]
  exact rawTruthProg_encode_bool κ

/-- Stage 6, the output: `(d, (Q, R))` and `(k, j, m)` in unary give the length in unary. -/
def g6 : PolyTimeFun ((Data × (Unary × Unary)) × (Unary × Unary × Unary)) Unary :=
  let d := fst.comp fst
  let cv := (finiteFunction tab).comp (((readVector gd).comp (readX.comp d)).pair (readK.comp d))
  let par := (fst.comp snd).pair ((snd.comp (snd.comp snd)).pair
    ((fst.comp (snd.comp fst)).pair (snd.comp (snd.comp fst))))
  linF.comp (cv.pair par)

theorem g6_apply (d : Data) (Q R : ℕ) (k j m : ℕ) :
    g6 ((d, (unary Q, unary R)), (unary k, unary j, unary m)) =
      linF (ucoef (coefAt (graphOfBits (readX d)) (readK d)), (unary k, unary m, unary Q, unary R)) := by
  simp only [g6, comp_apply, pair_apply, fst_apply, snd_apply, finiteFunction_apply, tab,
    readVector_apply]
  rfl

/-- **The core** of the calculator, on `(λ, n, d)`. -/
def core (c : ℕ) : Prog :=
  seq g1.code (seq (withCtx (SourceCompiler.boundsProg c)) (seq (withCtx ClockArithmetic.bothUnary)
    (seq g4.code (seq (withCtx (PauliSamplerParameters.prog c)) g6.code))))

theorem core_wellScoped (c : ℕ) : (core c).WellScoped 1 :=
  seq_wellScoped g1.closed (seq_wellScoped (withCtx_wellScoped (SourceCompiler.boundsProg_closed c))
    (seq_wellScoped (withCtx_wellScoped ClockArithmetic.bothUnary_closed)
      (seq_wellScoped g4.closed (seq_wellScoped
        (withCtx_wellScoped (PauliSamplerParameters.prog_closed c)) g6.closed))))

/-- The output of the core at `(λ, n, d)`. -/
def coreOut (c lam n : ℕ) (d : Data) : Unary :=
  g6 ((d, (unary (SourceCompiler.registerBits c lam n), unary (SourceCompiler.originalBound lam n))),
    PauliSamplerParameters.parameters c lam n)

/-- The cost of the core at `(λ, n, d)`, stage by stage. -/
def coreCost (c lam n : ℕ) (d : Data) : ℕ :=
  let Q := SourceCompiler.registerBits c lam n
  let R := SourceCompiler.originalBound lam n
  let ctx : Data := encode ((d, (lam, n)) : Data × (ℕ × ℕ))
  let ctx' : Data := encode ((d, (unary Q, unary R)) : Data × (Unary × Unary))
  g1.timeBound.eval (esize ((lam, n, d) : In0)) +
    (ctx.size + (encode (lam, n) : Data).size + SourceCompiler.boundsCost c lam n + 5) +
    (ctx.size + (encode (Q, R) : Data).size +
      (ClockArithmetic.unaryCost Q + ClockArithmetic.unaryCost R + esize Q + esize R + 2 * Q +
        2 * R + 20) + 5) +
    g4.timeBound.eval (esize (((d, (lam, n)), (unary Q, unary R)) :
      (Data × (ℕ × ℕ)) × (Unary × Unary))) +
    (ctx'.size + (encode (lam, n) : Data).size + PauliSamplerParameters.cost c lam n + 5) +
    g6.timeBound.eval (esize (((d, (unary Q, unary R)), PauliSamplerParameters.parameters c lam n) :
      (Data × (Unary × Unary)) × (Unary × Unary × Unary))) + 5

/-- **The run of the core.** -/
theorem core_runsLe (c lam n : ℕ) (d : Data) :
    RunsLe (core c) (encode ((lam, n, d) : In0)) (encode (coreOut c lam n d))
      (coreCost c lam n d) := by
  simp only [coreCost, coreOut]
  set Q := SourceCompiler.registerBits c lam n
  set R := SourceCompiler.originalBound lam n
  have h1 := RunsLe.pure g1 ((lam, n, d) : In0)
  obtain ⟨tb, htb, hb⟩ := SourceCompiler.boundsProg_runs_cost c lam n
  have h2 := RunsLe.withCtx (SourceCompiler.boundsProg_closed c)
    (encode ((d, (lam, n)) : Data × (ℕ × ℕ))) ⟨tb, htb, hb⟩
  obtain ⟨tu, htu, hu⟩ := ClockArithmetic.bothUnary_runs Q R
  have h3 := RunsLe.withCtx ClockArithmetic.bothUnary_closed
    (encode ((d, (lam, n)) : Data × (ℕ × ℕ))) ⟨tu, htu, hu⟩
  have h4 := RunsLe.pure g4 (((d, (lam, n)), (unary Q, unary R)) :
    (Data × (ℕ × ℕ)) × (Unary × Unary))
  obtain ⟨tp, htp, hp⟩ := PauliSamplerParameters.prog_runs_cost c lam n
  have h5 := RunsLe.withCtx (PauliSamplerParameters.prog_closed c)
    (encode ((d, (unary Q, unary R)) : Data × (Unary × Unary))) ⟨tp, htp, hp⟩
  have h6 := RunsLe.pure g6 (((d, (unary Q, unary R)), PauliSamplerParameters.parameters c lam n) :
    (Data × (Unary × Unary)) × (Unary × Unary × Unary))
  simp only [g1_apply, g4_apply] at h1 h4
  have w6 := g6.closed
  have w5 := seq_wellScoped (withCtx_wellScoped (PauliSamplerParameters.prog_closed c)) w6
  have w4 := seq_wellScoped g4.closed w5
  have w3 := seq_wellScoped (withCtx_wellScoped ClockArithmetic.bothUnary_closed) w4
  have w2 := seq_wellScoped (withCtx_wellScoped (SourceCompiler.boundsProg_closed c)) w3
  simp only [encode_prod, encode_unary] at h1 h2 h3 h4 h5 h6 ⊢
  have c5 := RunsLe.seq w6 h5 h6
  have c4 := RunsLe.seq w5 h4 c5
  have c3 := RunsLe.seq w4 h3 c4
  have c2 := RunsLe.seq w3 h2 c3
  have c1 := RunsLe.seq w2 h1 c2
  refine c1.mono (le_of_eq ?_)
  omega

/-! ## The calculator -/

/-- Inspect the index in place: at `n = 0` (and on malformed inputs) output `nil`, otherwise run
`p` on the input. -/
def lenWrap (p : Prog) : Prog := .elim 0 .nil (.elim 0 .nil (callVar 4 p))

theorem lenWrap_wellScoped {p : Prog} (hp : p.WellScoped 1) : (lenWrap p).WellScoped 1 :=
  ⟨by omega, trivial, by omega, trivial, callVar_wellScoped (by omega) hp⟩

theorem lenWrap_runs_zero (p : Prog) (d : Data) :
    (lenWrap p).Runs (.cons (encode (0 : ℕ)) d) .nil 3 :=
  Eval.elim_cons (i := 0) (by rfl) (Eval.elim_nil (i := 0) (by rfl) (Eval.nil _))

theorem lenWrap_runs_pos {p : Prog} (hp : p.WellScoped 1) {n : ℕ} (hn : 1 ≤ n)
    (d r : Data) (t : ℕ) (hr : p.Runs (.cons (encode n) d) r t) :
    (lenWrap p).Runs (.cons (encode n) d) r (t + (Data.cons (encode n) d).size + 4) := by
  have hne : encode n ≠ Data.nil := by
    intro h
    have hz : n = 0 := encode_injective (show encode n = encode (0 : ℕ) from h)
    omega
  cases he : encode n with
  | nil => exact False.elim (hne he)
  | cons a b =>
    rw [he] at hr
    have hcall := callVar_eval
      (env := [a, b, Data.cons a b, d, Data.cons (.cons a b) d]) (i := 4) hp (by rfl) hr
    have hinner := Eval.elim_cons (env := [Data.cons a b, d, Data.cons (.cons a b) d])
      (i := 0) (n := Prog.nil) (by rfl) hcall
    have houter := Eval.elim_cons (env := [Data.cons (.cons a b) d])
      (i := 0) (n := Prog.nil) (by rfl) hinner
    exact houter.cast_cost (by omega)

/-- The program of the calculator at `λ`: empty at `λ = 0`, otherwise the core with `λ` stored,
behind the index test. -/
def lenProg (c lam : ℕ) : Prog :=
  if lam = 0 then .nil else lenWrap (hardcode (core c) (encode lam))

theorem lenProg_wellScoped (c lam : ℕ) : (lenProg c lam).WellScoped 1 := by
  unfold lenProg
  split_ifs
  · trivial
  · exact lenWrap_wellScoped (hardcode_wellScoped (core_wellScoped c) _)

/-- **The answer-length calculator of the introspection verifier** at the constant `c` and
level `λ`. -/
def lenIntroC (c lam : ℕ) : Decider := ⟨lenProg c lam, lenProg_wellScoped c lam⟩

/-- The wrapper, as a polynomial-time map on descriptions. -/
def lenWrapF : PolyTimeFun Prog Prog :=
  ap₂ ClockSimulation.codeElim (const .nil)
    (ap₂ ClockSimulation.codeElim (const .nil) (ClockSimulation.codeCall 4))

theorem lenWrapF_apply (p : Prog) : lenWrapF p = lenWrap p := rfl

/-- **The calculator's program from `λ`, in polynomial time.** -/
def lenProgF (c : ℕ) : PolyTimeFun ℕ Prog :=
  ite (AuxiliaryProgram.equal (PolyTimeFun.id ℕ) (const 0)) (const .nil)
    (lenWrapF.comp ((PolyTimeFun.smn ℕ).comp ((const (core c)).pair (PolyTimeFun.id ℕ))))

theorem lenProgF_eq (c lam : ℕ) : lenProgF c lam = (lenIntroC c lam).prog := by
  simp only [lenProgF, PolyTimeFun.ite_apply, AuxiliaryProgram.equal_iff, id_apply, const_apply,
    comp_apply, pair_apply, PolyTimeFun.smn_apply, lenWrapF_apply]
  rfl

/-- The run of the calculator at positive `λ` and `n`. -/
theorem lenIntroC_runs_pos (c : ℕ) {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (d : Data) :
    RunsLe (lenIntroC c lam).prog (.cons (encode n) d) (encode (coreOut c lam n d))
      (coreCost c lam n d + (encode lam : Data).size + 2 * (Data.cons (encode n) d).size + 7) := by
  obtain ⟨t, ht, hr⟩ := core_runsLe c lam n d
  have hr' : (core c).Runs (.cons (encode lam) (.cons (encode n) d)) (encode (coreOut c lam n d)) t := by
    simpa only [encode_prod, encode_data] using hr
  have hh := hardcode_time (core_wellScoped c) hr'
  have hw := lenWrap_runs_pos (hardcode_wellScoped (core_wellScoped c) (encode lam)) hn d _ _ hh
  refine ⟨_, ?_, (show (lenProg c lam).Runs _ _ _ by rw [lenProg, if_neg (by omega)]; exact hw)⟩
  omega

/-! ## What the calculator outputs -/

/-- The length the calculator outputs on `(n, x, κ)`: `0` at `λ = 0` or `n = 0`, otherwise the
combination of the coefficients of the label `x`'s graph view decodes to. -/
def lenAt (c lam n : ℕ) (x : BitStr) (κ : Bool) : ℕ :=
  if lam = 0 ∨ n = 0 then 0 else
    lin (coefAt (graphOfBits x) κ) (kOf c lam n) (2 ^ jOf c lam n)
      (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n)

theorem length_coreOut (c lam n : ℕ) (x : BitStr) (κ : Bool) :
    (coreOut c lam n (encode (x, κ))).length =
      lin (coefAt (graphOfBits x) κ) (kOf c lam n) (2 ^ jOf c lam n)
        (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n) := by
  rw [coreOut, PauliSamplerParameters.parameters, g6_apply, length_linF, readX_encode,
    readK_encode]
  rfl

/-- **What the calculator outputs**, on every bit string and every `n`, `λ`. -/
theorem lenIntroC_lenIs (c lam n : ℕ) (x : BitStr) (κ : Bool) :
    LenIs (lenIntroC c lam) n x κ (lenAt c lam n x κ) := by
  by_cases hl : lam = 0
  · subst hl
    refine ⟨1, .nil, ?_, by simp [lenAt]⟩
    show (lenProg c 0).Runs _ _ _
    rw [lenProg, if_pos rfl]
    exact Eval.nil _
  by_cases hn : n = 0
  · subst hn
    refine ⟨3, .nil, ?_, by simp [lenAt]⟩
    show (lenProg c lam).Runs _ _ _
    rw [lenProg, if_neg hl, encode_prod]
    exact lenWrap_runs_zero _ _
  obtain ⟨t, -, hr⟩ := lenIntroC_runs_pos c (lam := lam) (n := n) (by omega) (by omega)
    (encode (x, κ))
  refine ⟨t, _, by rw [encode_prod]; exact hr, ?_⟩
  rw [← unary_length (coreOut c lam n (encode (x, κ))), encode_unary, length_spineList_ofNat,
    length_coreOut, lenAt, if_neg (by omega)]

/-- At positive `λ` and `n`, the output is the length of the label the graph view decodes to,
`0` when it does not decode. -/
theorem lenAt_eq (c : ℕ) {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (x : BitStr) (κ : Bool) :
    lenAt c lam n x κ =
      ((decodeView E (graphOfBits x)).map fun p => introLen c lam n κ p.2).getD 0 := by
  rw [lenAt, if_neg (by omega), coefAt]
  cases decodeView E (graphOfBits x) with
  | none => simp [lin]
  | some p =>
    simp only [Option.map_some, Option.getD_some]
    have hQ : SourceCompiler.registerBits c lam n = 2 ^ 2 ^ jOf c lam n * kOf c lam n := rfl
    rw [hQ, SourceCompiler.originalBound_eq, lin_coef]
    cases κ <;> rfl

/-- **The calculator at a detyped question**: at positive `λ` and `n`, on the bits of a detyped
question `q` (numbered as the reference verifier numbers them, `vectorEquiv`), it outputs the
readable (`κ = false`) or linear (`κ = true`) length of the label `q` decodes to, `0` when it
does not decode — the lengths of the presented game, `TypedData.detype`. -/
theorem lenIntroC_lenIs_question (c : ℕ) {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) {s : ℕ}
    (q : Coord Label (Fin s) → 𝔽₂) (κ : Bool) :
    LenIs (lenIntroC c lam) n (toBits (DeciderProgram.vectorEquiv s q)) κ
      (((typeOf E q).map (introLen c lam n κ)).getD 0) := by
  have h := lenIntroC_lenIs c lam n (toBits (DeciderProgram.vectorEquiv s q)) κ
  rw [lenAt_eq c hl hn, show DeciderProgram.vectorEquiv s q =
      push (registerEquiv s).toEmbedding q from rfl, DeciderProgram.graphOfBits_register] at h
  rw [typeOf, Option.map_map]
  exact h

/-- The same, read on a detyped tailored game whose typed lengths are `introLenR`,
`introLenL`. -/
theorem lenIntroC_lenIs_detype (c : ℕ) {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) {s : ℕ}
    (D : TypedData Label (Fin s)) (hR : D.lenR = introLenR c lam n)
    (hL : D.lenL = introLenL c lam n)
    (μ : (Coord Label (Fin s) → ZMod 2) → (Coord Label (Fin s) → ZMod 2) → ℝ)
    (hμ : ∀ x y, 0 ≤ μ x y) (hμ1 : ∑ x, ∑ y, μ x y = 1) (q : Coord Label (Fin s) → 𝔽₂) :
    LenIs (lenIntroC c lam) n (toBits (DeciderProgram.vectorEquiv s q)) false
        ((D.detype E μ hμ hμ1).lenR q) ∧
      LenIs (lenIntroC c lam) n (toBits (DeciderProgram.vectorEquiv s q)) true
        ((D.detype E μ hμ hμ1).lenL q) := by
  refine ⟨?_, ?_⟩
  · have h := lenIntroC_lenIs_question c hl hn q false
    simpa [TypedData.detype, hR, introLen] using h
  · have h := lenIntroC_lenIs_question c hl hn q true
    simpa [TypedData.detype, hL, introLen] using h

/-! ## The costs -/

theorem esize_le_four (x : ℕ) : esize x ≤ 4 * x + 1 :=
  (esize_nat_le x).trans (by have := (Nat.size_le.mpr Nat.lt_two_pow_self : x.size ≤ x); omega)

/-- The scale of the parameters at `u = λ n`: `2^{(2c + 2)(u + 2)}`. -/
def scale (c u : ℕ) : ℕ := 2 ^ ((2 * c + 2) * (u + 2))

theorem one_le_scale (c u : ℕ) : 1 ≤ scale c u := Nat.one_le_two_pow

/-- The parameters at positive `λ` and `n` are at most the scale. -/
theorem params_le_scale (c : ℕ) {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    lam ≤ scale c (lam * n) ∧ n ≤ scale c (lam * n) ∧ lam * n ≤ scale c (lam * n) ∧
      SourceCompiler.registerBits c lam n ≤ scale c (lam * n) ∧
      SourceCompiler.originalBound lam n ≤ scale c (lam * n) := by
  set u := lam * n with hu
  have hlu : lam ≤ u := Nat.le_mul_of_pos_right lam hn
  have hnu : n ≤ u := Nat.le_mul_of_pos_left n hl
  have hR : SourceCompiler.originalBound lam n ≤ scale c u :=
    Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  have huR : u < SourceCompiler.originalBound lam n := Nat.lt_two_pow_self
  have hlog : SourceCompiler.canonicalLog lam n ≤ u + 2 := by
    unfold SourceCompiler.canonicalLog; omega
  have hm := PauliSamplerParameters.registerPower_le c lam n
  have hk := PauliSamplerParameters.fieldBits_le c lam n
  have hw : c * SourceCompiler.canonicalLog lam n + 1 ≤ c * (u + 2) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left c hlog) 1
  have hQ : SourceCompiler.registerBits c lam n ≤ scale c u := by
    unfold SourceCompiler.registerBits scale
    calc 2 ^ SourceCompiler.registerPower c lam n * SourceCompiler.fieldBits c lam n
        ≤ 2 ^ (c * (u + 2) + 1) * 2 ^ (c * (u + 2) + 1) :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega))
            ((show SourceCompiler.fieldBits c lam n ≤ c * (u + 2) + 1 by omega).trans
              Nat.lt_two_pow_self.le)
      _ = 2 ^ (2 * c * (u + 2) + 2) := by rw [← pow_add]; ring_nf
      _ ≤ 2 ^ ((2 * c + 2) * (u + 2)) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
  exact ⟨by omega, by omega, by omega, hQ, hR⟩

/-- A majorant of the cost of the calculator at positive `λ` and `n`, in `z = scale + |d|`. -/
def costF (c z : ℕ) : ℕ :=
  g1.timeBound.eval (8 * z + 4) + (20 * z + 10 + DecisionPreparation.boundsMajorant c z) +
    (40 * z + 40 + 2 * PauliSamplerParameters.unaryMajorant z) + g4.timeBound.eval (20 * z + 20) +
    (20 * z + 20 + PauliSamplerParameters.costMajorant c z) +
    g6.timeBound.eval (20 * z + 6 * PauliSamplerParameters.widthBound c z + 20) + 30 * z + 30

theorem costF_polyBounded (c : ℕ) : PolyBounded (costF c) := by
  have hl : ∀ a b : ℕ, PolyBounded fun z => a * z + b := fun a b =>
    (PolyBounded.id.const_mul a).add_const b
  have hu : PolyBounded PauliSamplerParameters.unaryMajorant := by
    unfold PauliSamplerParameters.unaryMajorant
    repeat' first
      | apply PolyBounded.add
      | apply PolyBounded.mul
      | apply PolyBounded.const
      | exact PolyBounded.id
  have hw : PolyBounded (PauliSamplerParameters.widthBound c) := by
    unfold PauliSamplerParameters.widthBound
    exact ((PolyBounded.id.add_const 2).const_mul c).add_const 1
  unfold costF
  refine (((((((PolyBounded.eval _ (hl 8 4)).add ((hl 20 10).add
    (DecisionPreparation.boundsMajorant_polyBounded c))).add ((hl 40 40).add (hu.const_mul 2))).add
    (PolyBounded.eval _ (hl 20 20))).add ((hl 20 20).add
    (PauliSamplerParameters.costMajorant_polyBounded c))).add
    (PolyBounded.eval _ (((PolyBounded.id.const_mul 20).add (hw.const_mul 6)).add_const 20))).add
    (PolyBounded.id.const_mul 30)).add_const 30

/-- **The cost at positive `λ` and `n` is at most the majorant** at `z = scale + |d|`. -/
theorem cost_le_costF {c : ℕ} (hc : 1 ≤ c) {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (d : Data) :
    coreCost c lam n d + (encode lam : Data).size + 2 * (Data.cons (encode n) d).size + 7 ≤
      costF c (scale c (lam * n) + d.size) := by
  obtain ⟨hlz, hnz, huz, hQz, hRz⟩ := params_le_scale c hl hn
  simp only [coreCost, costF]
  change _ + (esize ((d, (lam, n)) : Data × (ℕ × ℕ)) + esize (lam, n) + _ + 5) +
    (esize ((d, (lam, n)) : Data × (ℕ × ℕ)) + esize (SourceCompiler.registerBits c lam n,
      SourceCompiler.originalBound lam n) + _ + 5) + _ +
    (esize ((d, (unary (SourceCompiler.registerBits c lam n),
      unary (SourceCompiler.originalBound lam n))) : Data × (Unary × Unary)) + esize (lam, n) +
      _ + 5) + _ + 5 + esize lam + 2 * (esize n + d.size + 1) + 7 ≤ _
  set z := scale c (lam * n) + d.size with hz
  set Q := SourceCompiler.registerBits c lam n
  set R := SourceCompiler.originalBound lam n
  have hlz' : lam ≤ z := by omega
  have hnz' : n ≤ z := by omega
  have huz' : lam * n ≤ z := by omega
  have hQ : Q ≤ z := by omega
  have hR : R ≤ z := by omega
  have hs : d.size ≤ z := by omega
  have el := esize_le_four lam
  have en := esize_le_four n
  have eQ := esize_le_four Q
  have eR := esize_le_four R
  have hb := DecisionPreparation.boundsCost_le_majorant hc hlz' hnz' huz'
  have hp := PauliSamplerParameters.cost_le_majorant hc hlz' hnz' huz'
  have huQ := PauliSamplerParameters.unaryCost_le hQ
  have huR := PauliSamplerParameters.unaryCost_le hR
  have hpar := PauliSamplerParameters.parameters_size_le hc huz'
  have h1 := polynomial_eval_mono g1.timeBound
    (show esize ((lam, n, d) : In0) ≤ 8 * z + 4 by simp only [esize_prod, esize_data]; omega)
  have h4 := polynomial_eval_mono g4.timeBound
    (show esize (((d, (lam, n)), (unary Q, unary R)) : (Data × (ℕ × ℕ)) × (Unary × Unary)) ≤
      20 * z + 20 by simp only [esize_prod, esize_data, esize_unary]; omega)
  have h6 := polynomial_eval_mono g6.timeBound
    (show esize (((d, (unary Q, unary R)), PauliSamplerParameters.parameters c lam n) :
      (Data × (Unary × Unary)) × (Unary × Unary × Unary)) ≤
        20 * z + 6 * PauliSamplerParameters.widthBound c z + 20 by
      rw [esize_prod, esize_prod, esize_prod, esize_data, esize_unary, esize_unary]; omega)
  simp only [esize_prod, esize_data, esize_unary] at h1 h4 h6 ⊢
  omega

/-- `A (u + 1) ≤ (u + 1)^C` once `A ≤ 2^{C - 1}`, for `u ≥ 1`. -/
theorem mul_le_pow {A u C : ℕ} (hu : 1 ≤ u) (hC : 1 ≤ C) (hA : A ≤ 2 ^ (C - 1)) :
    A * (u + 1) ≤ (u + 1) ^ C := by
  have h2 : 2 ^ (C - 1) ≤ (u + 1) ^ (C - 1) := Nat.pow_le_pow_left (by omega) _
  calc A * (u + 1) ≤ (u + 1) ^ (C - 1) * (u + 1) := Nat.mul_le_mul_right _ (hA.trans h2)
    _ = (u + 1) ^ C := by rw [← pow_succ]; congr 1; omega

theorem lin_coef_le (t : Label) (κ : Bool) (k m Q R : ℕ) :
    lin (coef t κ) k m Q R ≤ 2 * k + m * k + 2 * Q + R + 3 := by
  rcases t with p | ⟨t, w⟩
  · cases κ <;> cases p <;>
      first
      | (rename_i W; cases W) <;> simp [coef, lin] <;> omega
      | simp [coef, lin]
  · cases κ <;> cases t <;> simp [coef, lin] <;> omega

theorem lin_coefAt_le (g : Graph.Coord Label → 𝔽₂) (κ : Bool) (k m Q R : ℕ) :
    lin (coefAt g κ) k m Q R ≤ 2 * k + m * k + 2 * Q + R + 3 := by
  unfold coefAt
  cases decodeView E g with
  | none => simp [lin]
  | some p => exact lin_coef_le p.2 κ k m Q R

/-- **The costs of the calculator**, in the shape of `Introspection.budget`: a constant `C` with
the calculator within `2^{(λn + 1)^C}` at degree `C` on every input, and its lengths at most
`2^{(λn + 1)^C}`. -/
theorem lenIntroC_budget {c : ℕ} (hc : 1 ≤ c) : ∃ C : ℕ, ∀ lam n : ℕ,
    (lenIntroC c lam).TimeBoundAt n (ansBound C lam n) C ∧
      LenBound (lenIntroC c lam) n (ansBound C lam n) := by
  obtain ⟨L, hL⟩ := (costF_polyBounded c).exists_le_pow
  set A := 4 * (c + 1) * L + 4 * c + 8 with hA
  refine ⟨L + A + 1, fun lam n => ⟨fun d => ?_, ?_⟩⟩
  · have hs := Data.size_pos d
    have hpos : 1 ≤ (d.size + 1) ^ (L + A + 1) := Nat.one_le_pow _ _ (by omega)
    have hab : 1 ≤ ansBound (L + A + 1) lam n := Nat.one_le_two_pow
    by_cases hl : lam = 0
    · subst hl
      refine ⟨.nil, 1, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
      show (lenProg c 0).Runs _ _ _
      rw [lenProg, if_pos rfl]
      exact Eval.nil _
    by_cases hn : n = 0
    · subst hn
      refine ⟨.nil, 3, ?_, ?_⟩
      · have h2 : 2 ≤ (d.size + 1) ^ (L + A + 1) :=
          (show 2 ≤ d.size + 1 by omega).trans (Nat.le_self_pow (by omega) _)
        simp only [ansBound, Nat.mul_zero, Nat.zero_add, one_pow, pow_one]
        omega
      · show (lenProg c lam).Runs _ _ _
        rw [lenProg, if_neg hl]
        exact lenWrap_runs_zero _ _
    have hl1 : 1 ≤ lam := by omega
    have hn1 : 1 ≤ n := by omega
    obtain ⟨t, ht, hr⟩ := lenIntroC_runs_pos c hl1 hn1 d
    refine ⟨_, t, ?_, hr⟩
    set u := lam * n with hu
    have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hsc := one_le_scale c u
    have hz : 2 ≤ scale c u + d.size := by omega
    have hcost := (cost_le_costF hc hl1 hn1 d).trans (hL _ hz)
    -- `z ≤ scale · (|d| + 1)`
    have hz' : scale c u + d.size ≤ scale c u * (d.size + 1) := by nlinarith
    have hzL : (scale c u + d.size) ^ L ≤ scale c u ^ L * (d.size + 1) ^ L := by
      rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hz' L
    -- `scale^L ≤ 2^{(u + 1)^C}`
    have hexp : (2 * c + 2) * (u + 2) * L ≤ (u + 1) ^ (L + A + 1) := by
      have h1 : (2 * c + 2) * (u + 2) * L ≤ (4 * (c + 1) * L) * (u + 1) :=
        calc (2 * c + 2) * (u + 2) * L = (2 * c + 2) * L * (u + 2) := by ring
          _ ≤ (2 * c + 2) * L * (2 * (u + 1)) := Nat.mul_le_mul_left _ (by omega)
          _ = (4 * (c + 1) * L) * (u + 1) := by ring
      have h2 : 4 * (c + 1) * L ≤ 2 ^ (L + A + 1 - 1) :=
        (show 4 * (c + 1) * L ≤ L + A + 1 - 1 by omega).trans Nat.lt_two_pow_self.le
      exact h1.trans (mul_le_pow hu1 (by omega) h2)
    have hscale : scale c u ^ L ≤ ansBound (L + A + 1) lam n := by
      unfold scale ansBound
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) hexp
    have hdeg : (d.size + 1) ^ L ≤ (d.size + 1) ^ (L + A + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc t ≤ (scale c u + d.size) ^ L := ht.trans hcost
      _ ≤ scale c u ^ L * (d.size + 1) ^ L := hzL
      _ ≤ ansBound (L + A + 1) lam n * (d.size + 1) ^ (L + A + 1) := Nat.mul_le_mul hscale hdeg
  · intro x κ m hm
    rw [hm.unique (lenIntroC_lenIs c lam n x κ), lenAt]
    split_ifs with h0
    · exact Nat.zero_le _
    have hl1 : 1 ≤ lam := by omega
    have hn1 : 1 ≤ n := by omega
    obtain ⟨-, -, -, hQ, hR⟩ := params_le_scale c hl1 hn1
    set u := lam * n with hu
    have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hle := lin_coefAt_le (graphOfBits x) κ (kOf c lam n) (2 ^ jOf c lam n)
      (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n)
    have hQk : SourceCompiler.registerBits c lam n = 2 ^ 2 ^ jOf c lam n * kOf c lam n := rfl
    have hk : kOf c lam n ≤ SourceCompiler.registerBits c lam n := by
      rw [hQk]; exact Nat.le_mul_of_pos_left _ Nat.one_le_two_pow
    have hmk : 2 ^ jOf c lam n * kOf c lam n ≤ SourceCompiler.registerBits c lam n := by
      rw [hQk]; exact Nat.mul_le_mul_right _ Nat.lt_two_pow_self.le
    have h9 : 2 * kOf c lam n + 2 ^ jOf c lam n * kOf c lam n +
        2 * SourceCompiler.registerBits c lam n + SourceCompiler.originalBound lam n + 3 ≤
          2 ^ 4 * scale c u := by
      have := one_le_scale c u
      omega
    have hexp : 4 + (2 * c + 2) * (u + 2) ≤ (u + 1) ^ (L + A + 1) := by
      have h1 : 4 + (2 * c + 2) * (u + 2) ≤ (4 * c + 8) * (u + 1) := by nlinarith
      have h2 : 4 * c + 8 ≤ 2 ^ (L + A + 1 - 1) :=
        (show 4 * c + 8 ≤ L + A + 1 - 1 by omega).trans Nat.lt_two_pow_self.le
      exact h1.trans (mul_le_pow hu1 (by omega) h2)
    calc _ ≤ _ := hle
      _ ≤ 2 ^ 4 * scale c u := h9
      _ = 2 ^ (4 + (2 * c + 2) * (u + 2)) := by rw [scale, ← pow_add]
      _ ≤ ansBound (L + A + 1) lam n := Nat.pow_le_pow_right (by norm_num) hexp

/-- The calculator halts at every question, of every dimension. -/
theorem lenIntroC_lenTotal (c lam n dim : ℕ) : LenTotal (lenIntroC c lam) n dim :=
  fun x _ κ => ⟨_, lenIntroC_lenIs c lam n x κ⟩

/-! ## At the constant of `Introspection.seven` -/

/-- **The answer-length calculator `L^intro_λ`** of the tailored presentation of
`Introspection.seven`. -/
def lenIntro (lam : ℕ) : Decider := lenIntroC sevenConstant lam

/-- Its program from `λ`, in polynomial time. -/
def lenIntroProg : PolyTimeFun ℕ Prog := lenProgF sevenConstant

theorem lenIntroProg_eq (lam : ℕ) : lenIntroProg lam = (lenIntro lam).prog :=
  lenProgF_eq sevenConstant lam

/-- **Correctness**: at positive `λ` and `n`, at every detyped question, the presented lengths
of the label the question decodes to (`0` when it does not decode). -/
theorem lenIntro_lenIs {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) {s : ℕ}
    (q : Coord Label (Fin s) → 𝔽₂) (κ : Bool) :
    LenIs (lenIntro lam) n (toBits (DeciderProgram.vectorEquiv s q)) κ
      (((typeOf E q).map (introLen sevenConstant lam n κ)).getD 0) :=
  lenIntroC_lenIs_question sevenConstant hl hn q κ

/-- At `λ = 0` or `n = 0`, the calculator outputs `0` everywhere. -/
theorem lenIntro_lenIs_zero {lam n : ℕ} (h : lam = 0 ∨ n = 0) (x : BitStr) (κ : Bool) :
    LenIs (lenIntro lam) n x κ 0 := by
  have := lenIntroC_lenIs sevenConstant lam n x κ
  rwa [lenAt, if_pos h] at this

/-- **The costs**, in the shape of `Introspection.budget`. -/
theorem lenIntro_budget : ∃ C : ℕ, ∀ lam n : ℕ,
    (lenIntro lam).TimeBoundAt n (Introspection.budget C lam n).D (Introspection.budget C lam n).k ∧
      LenBound (lenIntro lam) n (Introspection.budget C lam n).B :=
  lenIntroC_budget one_le_sevenConstant

/-- The calculator halts at every question. -/
theorem lenIntro_lenTotal (lam n dim : ℕ) : LenTotal (lenIntro lam) n dim :=
  lenIntroC_lenTotal sevenConstant lam n dim

end MIPRE.Tailored.Intro.LenIntro

end
end

/- MIPRE.Background.Tailored.Intro.Budget -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The output's sampler within the budget at `λ`

The output tailored verifier at `λ` has the introspection verifier's sampler at `Cλ`, which is
within `seven`'s budget at `Cλ` (`sevenC_spec`). Since `C λ n + 1 ≤ (λ n + 1)^C`, that budget is
within the budget at `λ` with the exponent multiplied by `C` (`sampler_within`).
-/

namespace MIPRE.Tailored.Intro.Budget

open Cost MIPRE.Introspection

/-- Bernoulli's inequality, on the naturals. -/
theorem mul_add_one_le_pow (C x : ℕ) : C * x + 1 ≤ (x + 1) ^ C := by
  induction C with
  | zero => simp
  | succ C ih =>
    rw [pow_succ]
    nlinarith [Nat.one_le_pow C (x + 1) (by omega)]

theorem budget_pow_le (C lam n s : ℕ) :
    (C * lam * n + 1) ^ s ≤ (lam * n + 1) ^ (C * s) := by
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  rw [mul_assoc]
  exact mul_add_one_le_pow C (lam * n)

/-- **The output's sampler at `Cλ` is within the budget at `λ`**, with the exponent
`C · sevenC`. -/
theorem sampler_within (source : Prog × Prog) {C : ℕ} (hC : 1 ≤ C) (lam n : ℕ) :
    (PauliSampler.finalSampler sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 7
        (C * lam)).TimeBoundAt n ((lam * n + 1) ^ (C * sevenC)) (C * sevenC) ∧
      (PauliSampler.finalSampler sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 7
        (C * lam)).dim n ≤ (lam * n + 1) ^ (C * sevenC) := by
  obtain ⟨hS, hd, -⟩ := sevenC_spec.1 source (C * lam) n
  refine ⟨hS.mono (budget_pow_le C lam n sevenC) (Nat.le_mul_of_pos_left _ hC), ?_⟩
  exact hd.trans (budget_pow_le C lam n sevenC)

end MIPRE.Tailored.Intro.Budget

end

/- MIPRE.Background.Tailored.Intro.Output -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The output tailored verifier of the introspection presentation, from its specification

The output tailored verifier at `λ` has `seven`'s sampler and two programs, an answer-length
calculator `L` and a linear-constraints processor `P`. At an index `n` they meet the
specification `IntroSpec` when, at every question `vectorEquiv x` of the detyped presentation,
`L` outputs the presented game's lengths and `P` its constraints. Then the output's `n`-th game
extends the presented one along `vectorEquiv` (`extends_presented`), so it has its value and its
perfect ZPC strategies.

On the other side, the detyped game the presentation is compared with is the reference
verifier's game read along `vectorEquiv` (`quantumValue_H`), whose value is the value of
`seven`'s output (`output_val_eq_reference`). So the output's `val*` is at most the value of
`seven`'s output at the same index (`valStar_output_le`).
-/

namespace MIPRE.Tailored.Intro.Output

open Cost CL MIPRE.SAT MIPRE.Introspection MIPRE.QLD SourceCompiler PauliSamplerParameters
open DecisionCompiler CL.Detyping.DeciderProgram Typed Classical

variable (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam n : ℕ) (U : ClockedUniversalMachine)
  (V : Verifier 7)

/-- The reference verifier at index `n`. -/
noncomputable abbrev Ref : Verifier 5 :=
  reference c hc he U (V.sampler.prog, V.decider.prog) lam n

/-- **The detyped game is the reference verifier's game, read along `vectorEquiv`.** -/
theorem quantumValue_H :
    quantumValue (Sound.H c hc he lam n U V) =
      quantumValue ((Ref c hc he lam n U V).game n (outerBound c lam n)) := by
  refine quantumValue_eq_of_equiv_support ((Ref c hc he lam n U V).game n (outerBound c lam n))
    (Sound.H c hc he lam n U V) (vectorEquiv (PauliSampler.dimension c lam n))
    (vectorEquiv (PauliSampler.dimension c lam n)) (.refl _) (.refl _) (fun x y => ?_)
    (fun x y _ a b => ?_)
  · exact (verifier_game_mu graph (extendedSampler c hc he lam) _ _ _ _ n x y).symm
  · exact (verifier_game_D graph (extendedSampler c hc he lam) _ _ _ _ n x y a b).symm

variable {c hc he lam n U V} in
/-- **The presentation's value is at most that of `seven`'s output**, on the input's normal
form verifier. -/
theorem valStar_presented_le_output (T : TailoredVerifier 7) (hc2 : 2 ≤ c)
    {hs : V.sampler.dim (2 ^ n) ≤ registerBits c lam n}
    {kg : ∀ S : Finset (Fin (registerBits c lam n)), CL.RegLinear 𝔽₂ S →
      List (Fin (registerBits c lam n) → 𝔽₂)}
    (hkg : KerGens (registerBits c lam n) kg) (hacc : AcceptsAsInput T V n)
    (hV : V.IsBounded lam) (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    (presented graph (Sound.H c hc he lam n U V) (Sound.tdata c hc he lam n T V hs kg)).valStar ≤
      (output c hc he U (V.sampler.prog, V.decider.prog) lam).val .tensor n
        (outerBound c lam n) := by
  rw [output_val_eq_reference .tensor c hc he U _ hl hn le_rfl, ValueModel.tensor_val,
    ← quantumValue_H]
  exact Sound.valStar_tpresented_le hc2 hkg hacc U hV hn

/-! ## The output tailored verifier and its specification -/

/-- The output tailored verifier with programs `L` and `P`: `seven`'s sampler. -/
noncomputable def outTV (L P : Decider) : TailoredVerifier 5 :=
  ⟨PauliSampler.finalSampler c hc he 7 lam, L, P⟩

variable {lam n} in
include U V in
/-- The detyped questions, as the output's questions. -/
noncomputable def qe (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    (CL.Detyping.Coord DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)) → ZMod 2) ≃
      (Fin ((PauliSampler.finalSampler c hc he 7 lam).dim n) → 𝔽₂) :=
  (vectorEquiv (PauliSampler.dimension c lam n)).trans
    (Verifier.dimensionEquiv (samplerAgreement_reference c hc he U (V.sampler.prog,
      V.decider.prog) hl hn).symm.dimension)

variable {lam n} in
/-- **The specification of the output's two programs at index `n`**: at every detyped question
the answer-length calculator outputs the presented game's lengths, and the linear-constraints
processor its constraints. -/
structure IntroSpec (hl : 1 ≤ lam) (hn : 1 ≤ n)
    (G : TailoredGame (CL.Detyping.Coord DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)) → ZMod 2))
    (L P : Decider) : Prop where
  lenR_eq : ∀ x, LenIs L n (toBits (qe c hc he U V hl hn x)) false (G.lenR x)
  lenL_eq : ∀ x, LenIs L n (toBits (qe c hc he U V hl hn x)) true (G.lenL x)
  cons_eq : ∀ x y aR bR,
    LpIs P n (toBits (qe c hc he U V hl hn x)) (toBits (qe c hc he U V hl hn y)) aR bR (G.cons x y aR bR)

theorem lenOf_eq_of {ℓ : ℕ} {W : TailoredVerifier ℓ} {n : ℕ} {x : BitStr} {κ : Bool} {k : ℕ}
    (h : LenIs W.len n x κ k) : W.lenOf n x κ = k := by
  have hex : ∃ m, LenIs W.len n x κ m := ⟨_, h⟩
  rw [TailoredVerifier.lenOf, dif_pos hex]
  exact hex.choose_spec.unique h

variable {c hc he lam n U V} in
/-- **The output's game extends the presented game along the detyped questions.** -/
theorem extends_presented {hl : 1 ≤ lam} {hn : 1 ≤ n} {T : TailoredVerifier 7}
    {hs : V.sampler.dim (2 ^ n) ≤ registerBits c lam n}
    {kg : ∀ S : Finset (Fin (registerBits c lam n)), CL.RegLinear 𝔽₂ S →
      List (Fin (registerBits c lam n) → 𝔽₂)} {L P : Decider}
    (h : IntroSpec c hc he U V hl hn (presented graph (Sound.H c hc he lam n U V)
      (Sound.tdata c hc he lam n T V hs kg)) L P) :
    ((outTV c hc he lam L P).tgame n).Extends
      (presented graph (Sound.H c hc he lam n U V) (Sound.tdata c hc he lam n T V hs kg))
      (qe c hc he U V hl hn).toEmbedding where
  μ_eq x y := by
    have h1 := Verifier.game_mu_dimensionEquiv (T := 0)
      (samplerAgreement_reference c hc he U (V.sampler.prog, V.decider.prog) hl hn).symm
      (vectorEquiv _ x) (vectorEquiv _ y)
    exact h1.trans (verifier_game_mu graph (extendedSampler c hc he lam) _ _ _ _ n x y)
  support x' y' _ := ⟨⟨_, (qe c hc he U V hl hn).apply_symm_apply x'⟩, ⟨_, (qe c hc he U V hl hn).apply_symm_apply y'⟩⟩
  lenR_eq x := lenOf_eq_of (h.lenR_eq x)
  lenL_eq x := lenOf_eq_of (h.lenL_eq x)
  cons_eq x y := by
    funext aR bR
    exact TailoredVerifier.consOf_eq_of _
      (fun κ => Bool.casesOn (motive := fun κ => ∃ k, LenIs L n _ κ k) κ
        ⟨_, h.lenR_eq x⟩ ⟨_, h.lenL_eq x⟩)
      (fun κ => Bool.casesOn (motive := fun κ => ∃ k, LenIs L n _ κ k) κ
        ⟨_, h.lenR_eq y⟩ ⟨_, h.lenL_eq y⟩) (h.cons_eq x y aR bR)

/-! ## Soundness -/

variable {c hc he lam n U V} in
/-- **The output's `val*` is at most the value of `seven`'s output.** -/
theorem valStar_outTV_le {hl : 1 ≤ lam} {hn : 1 ≤ n} (T : TailoredVerifier 7) (hc2 : 2 ≤ c)
    {hs : V.sampler.dim (2 ^ n) ≤ registerBits c lam n}
    {kg : ∀ S : Finset (Fin (registerBits c lam n)), CL.RegLinear 𝔽₂ S →
      List (Fin (registerBits c lam n) → 𝔽₂)} {L P : Decider}
    (hkg : KerGens (registerBits c lam n) kg) (hacc : AcceptsAsInput T V n)
    (hV : V.IsBounded lam)
    (h : IntroSpec c hc he U V hl hn (presented graph (Sound.H c hc he lam n U V)
      (Sound.tdata c hc he lam n T V hs kg)) L P) :
    (outTV c hc he lam L P).valStar n ≤
      (output c hc he U (V.sampler.prog, V.decider.prog) lam).val .tensor n
        (outerBound c lam n) := by
  rw [TailoredVerifier.valStar, (extends_presented h).valStar_eq]
  exact valStar_presented_le_output T hc2 hkg hacc hV hl hn

/-- **Soundness of the output, through `seven`.** -/
theorem soundness_seven {lam n : ℕ} {V : Verifier 7} {hl : 1 ≤ lam} {hn : 1 ≤ n}
    (T : TailoredVerifier 7)
    {hs : V.sampler.dim (2 ^ n) ≤ registerBits sevenConstant lam n}
    {kg : ∀ S : Finset (Fin (registerBits sevenConstant lam n)), CL.RegLinear 𝔽₂ S →
      List (Fin (registerBits sevenConstant lam n) → 𝔽₂)} {L P : Decider}
    (hkg : KerGens (registerBits sevenConstant lam n) kg) (hacc : AcceptsAsInput T V n)
    (hV : V.IsBounded lam)
    (h : IntroSpec sevenConstant one_le_sevenConstant sevenConstant_spec.2.1
      selfClockedUniversal V hl hn
      (presented graph (Sound.H sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 lam n
        selfClockedUniversal V)
        (Sound.tdata sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 lam n T V hs kg))
      L P)
    {ε : ℝ} (hε : 0 < ε)
    (hv : 1 - ε < (outTV sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 lam L P).valStar n) :
    1 - delta (CompiledSoundness.coefficient sevenConstant) CompiledSoundness.exponent lam n ε ≤
      V.val .tensor (2 ^ n) ((2 ^ n) ^ lam) := by
  apply sevenOutput_soundness .tensor ValueModel.tensor_projApprox QLD.approxSoundIn_tensor
    V lam n ε hV hn hε
  have hB : outerBound sevenConstant lam n ≤ ansBound sevenC lam n := by
    simpa only [DecisionCompiler.cutoffAt, show ¬(lam = 0 ∨ n = 0) by omega, ↓reduceIte] using
      sevenC_spec.2.2 lam n
  rw [output_val_cutoff .tensor _ _ _ _ _ hl hn hB]
  exact hv.trans_le (valStar_outTV_le T sevenConstant_spec.1 hkg hacc hV h)

/-! ## Completeness -/

variable {c hc he lam n U V} in
/-- **Completeness of the output**: a perfect PCC strategy of the reference verifier's typed game
meeting the three conditions of `Complete.hasPerfectZPC_tpresented` gives a perfect ZPC strategy
of the output's `n`-th game. -/
theorem hasPerfectZPC_outTV {hl : 1 ≤ lam} {hn : 1 ≤ n} (T : TailoredVerifier 7) (hc2 : 2 ≤ c)
    {hs : V.sampler.dim (2 ^ n) ≤ registerBits c lam n}
    {kg : ∀ S : Finset (Fin (registerBits c lam n)), CL.RegLinear 𝔽₂ S →
      List (Fin (registerBits c lam n) → 𝔽₂)} {L P : Decider}
    (hkg : KerGens (registerBits c lam n) kg) (hacc : AcceptsAsInput T V n)
    (hV : V.IsBounded lam)
    (h : IntroSpec c hc he U V hl hn (presented graph (Sound.H c hc he lam n U V)
      (Sound.tdata c hc he lam n T V hs kg)) L P)
    (R : SyncStrategy (rawGame c hc he U (V.sampler.prog, V.decider.prog) lam n).doubled)
    (hR : R.IsPCC) (hval : R.value = 1)
    (hsupp : ∀ q a, ¬Complete.okT T V c lam hs q.2 a → R.P.M q a = 0)
    (hperm : ∀ q (i : ℕ), IsSignedPerm
      (pvmObs (R.P.M q) fun a => bitSign ((Complete.encT T V c lam hs q.2 a).getD i false)))
    (hdiag : ∀ q (i : ℕ), i < (Sound.tdata c hc he lam n T V hs kg).lenR q.2.1 →
      (pvmObs (R.P.M q) fun a =>
        bitSign ((Complete.encT T V c lam hs q.2 a).getD i false)).IsDiag) :
    (outTV c hc he lam L P).HasPerfectZPC n :=
  (extends_presented h).doubled.hasPerfectZPC
    (Complete.hasPerfectZPC_tpresented hc2 hkg hacc U hV hn R hR hval hsupp hperm hdiag)

/-! ## The input's normal form verifier -/

/-- **The input's normal form verifier accepts as the input does.** -/
theorem acceptsAsInput_ofTNFVT (T : TailoredVerifier 7) (U0 : UniversalMachine) (n : ℕ) :
    AcceptsAsInput T (T.ofTNFVT U0) n := by
  intro xs ys a b hx hy
  have ex : toBits (ofBits (T.sampler.dim (2 ^ n)) xs) = xs := toBits_ofBits hx
  have ey : toBits (ofBits (T.sampler.dim (2 ^ n)) ys) = ys := toBits_ofBits hy
  have h := T.ofTNFVT_accepts_iff U0 (2 ^ n) (ofBits _ xs) (ofBits _ ys) a b
  rw [ex, ey] at h
  rw [h]
  simp only [TailoredGame.Accepts, TailoredGame.len, TailoredVerifier.tgame, ex, ey]

/-! ## The loss -/

/-- **A larger parameter in the loss is absorbed by the coefficient**: for `C ≥ 1`, `a ≥ 1`,
`δ(a, b, Cλ, n, ε) ≤ δ(a C^a, b, λ, n, ε)` when `λ n ≥ 1`. -/
theorem delta_mul_le {a b : ℝ} (ha : 1 ≤ a) (hb : 0 < b) {C lam n : ℕ} (hC : 1 ≤ C)
    (hl : 1 ≤ lam) (hn : 1 ≤ n) {ε : ℝ} (hε : 0 ≤ ε) :
    delta a b (C * lam) n ε ≤ delta (a * (C : ℝ) ^ a) b lam n ε := by
  unfold delta
  have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
  have hx : (1 : ℝ) ≤ (lam : ℝ) * n := by
    have : (1 : ℝ) ≤ lam := by exact_mod_cast hl
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  have hx0 : (0 : ℝ) ≤ (lam : ℝ) * n := by linarith
  have hCa : (1 : ℝ) ≤ (C : ℝ) ^ a := Real.one_le_rpow hC' (by linarith)
  have ha' : a ≤ a * (C : ℝ) ^ a := le_mul_of_one_le_right (by linarith) hCa
  push_cast
  rw [show (C : ℝ) * lam * n = C * (lam * n) by ring,
    Real.mul_rpow (by linarith) hx0]
  have heb : 0 ≤ ε ^ b := Real.rpow_nonneg hε b
  have h1 : (C : ℝ) ^ a * ((lam : ℝ) * n) ^ a ≤ (C : ℝ) ^ a * ((lam : ℝ) * n) ^ (a * (C : ℝ) ^ a) :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx ha') (by positivity)
  have h2 : ((C : ℝ) * (lam * n)) ^ (-b) ≤ ((lam : ℝ) * n) ^ (-b) := by
    apply Real.rpow_le_rpow_of_nonpos (by linarith) ?_ (by linarith)
    nlinarith
  have h3 : 0 ≤ ((lam : ℝ) * n) ^ (-b) := Real.rpow_nonneg hx0 _
  calc a * ((C : ℝ) ^ a * ((lam : ℝ) * n) ^ a * ε ^ b + ((C : ℝ) * (lam * n)) ^ (-b))
      ≤ a * ((C : ℝ) ^ a * ((lam : ℝ) * n) ^ (a * (C : ℝ) ^ a) * ε ^ b + ((lam : ℝ) * n) ^ (-b)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        exact add_le_add (mul_le_mul_of_nonneg_right h1 heb) h2
    _ ≤ a * (C : ℝ) ^ a * (((lam : ℝ) * n) ^ (a * (C : ℝ) ^ a) * ε ^ b + ((lam : ℝ) * n) ^ (-b)) := by
        have : 0 ≤ ((lam : ℝ) * n) ^ (a * (C : ℝ) ^ a) * ε ^ b :=
          mul_nonneg (Real.rpow_nonneg hx0 _) heb
        nlinarith

/-! ## Soundness in the contract's form -/

theorem lenOf_le_of_isBounded {T : TailoredVerifier 7} {lam m : ℕ} (hT : T.IsBounded lam)
    (hm : 2 ≤ m) (x : BitStr) (κ : Bool) : T.lenOf m x κ ≤ m ^ lam := by
  unfold TailoredVerifier.lenOf
  split_ifs with h
  · exact (hT.1 m hm).2.2.2.2 x κ _ h.choose_spec
  · exact Nat.zero_le _

/-- A `λ`-bounded tailored verifier's answers at index `m ≥ 2` have at most `m^(λ+1)` bits. -/
theorem maxLen_le_of_isBounded {T : TailoredVerifier 7} {lam m : ℕ} (hT : T.IsBounded lam)
    (hm : 2 ≤ m) : (T.tgame m).maxLen ≤ m ^ (lam + 1) := by
  apply Finset.sup_le
  intro x _
  have h1 := lenOf_le_of_isBounded hT hm (toBits x) false
  have h2 := lenOf_le_of_isBounded hT hm (toBits x) true
  change T.lenOf m (toBits x) false + T.lenOf m (toBits x) true ≤ _
  rw [pow_succ]
  nlinarith

/-- **Soundness of the output, in the contract's form**: for a `λ`-bounded input whose normal
form verifier is `Cλ`-bounded (`C ≥ 2`), when the output's programs meet the specification at
`Cλ`, `val*` of the output above `1 - ε` gives `val*` of the input at `2^n` at least
`1 - δ(a C^a, b, λ, n, ε)`, with `seven`'s `a` and `b`. -/
theorem soundness_contract (T : TailoredVerifier 7) (U0 : UniversalMachine) {C lam n : ℕ}
    (hC : 2 ≤ C) (hl : 1 ≤ lam) (hn : 1 ≤ n) (hT : T.IsBounded lam)
    (hV : (T.ofTNFVT U0).IsBounded (C * lam))
    {hs : (T.ofTNFVT U0).sampler.dim (2 ^ n) ≤ registerBits sevenConstant (C * lam) n}
    {kg : ∀ S : Finset (Fin (registerBits sevenConstant (C * lam) n)), CL.RegLinear 𝔽₂ S →
      List (Fin (registerBits sevenConstant (C * lam) n) → 𝔽₂)} {L P : Decider}
    (hkg : KerGens (registerBits sevenConstant (C * lam) n) kg)
    {hl' : 1 ≤ C * lam}
    (h : IntroSpec sevenConstant one_le_sevenConstant sevenConstant_spec.2.1
      selfClockedUniversal (T.ofTNFVT U0) hl' hn
      (presented graph (Sound.H sevenConstant one_le_sevenConstant sevenConstant_spec.2.1
        (C * lam) n selfClockedUniversal (T.ofTNFVT U0))
        (Sound.tdata sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 (C * lam) n T
          (T.ofTNFVT U0) hs kg)) L P)
    {ε : ℝ} (hε : 0 < ε)
    (hv : 1 - ε < (outTV sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 (C * lam)
      L P).valStar n) :
    1 - delta (CompiledSoundness.coefficient sevenConstant * (C : ℝ) ^
        CompiledSoundness.coefficient sevenConstant) CompiledSoundness.exponent lam n ε ≤
      T.valStar (2 ^ n) := by
  have h7 := soundness_seven T hkg (acceptsAsInput_ofTNFVT T U0 n) hV h hε hv
  have hm : 2 ≤ 2 ^ n := (two_le_exp_index_iff n).mpr hn
  have hlen : (T.tgame (2 ^ n)).maxLen ≤ (2 ^ n) ^ (C * lam) :=
    (maxLen_le_of_isBounded hT hm).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  rw [Verifier.val_tensor, T.valStar_ofTNFVT U0 _ _ hlen] at h7
  have hd := delta_mul_le (CompiledSoundness.coefficient_one_le sevenConstant)
    CompiledSoundness.exponent_pos (by omega : 1 ≤ C) hl hn hε.le (n := n)
  linarith

end MIPRE.Tailored.Intro.Output

end

/- MIPRE.Background.Tailored.Intro.LpIntroCons -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The constraints of the introspection processor at a pair of detyped questions

Issue #281. The processor's core (`mainP`) on the environment, the two readable answers and the
two detyped questions: it decodes the edge of the two graph views (`edgeSel`, the router's
`selectedEdge` as a finite table), branches on it over the finite label alphabet
(`Cost.PolyTimeFun.choose`), checks the readable lengths, and computes the constraints of
`Typed.consRaw` at the edge's labels (`rawP`): the Pauli basis test (`pauliConsProg`), the Pauli
to auxiliary clauses (`pauliAuxP`, in either order), and the auxiliary pairs (`auxPairP`).

`mainP_spec`: on the environment of a bounded input and the bits of two detyped questions, the
output is the detyped game's constraints, `TypedData.detype`'s `cons` on `Sound.tdata`.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.LpIntro

open Cost Cost.Data Cost.PolyTimeFun CL MIPRE.Introspection InputRuns MIPRE.QLD
open CL.Detyping CL.Detyping.Program

/-- The labels. -/
abbrev Label := DecisionKernel.Label

/-! ## The lengths of a label -/

/-- The length of kind `κ` of a label, in unary (`LenIntro.lin` on the parameters). -/
def lenU (t : Label) (κ : Bool) : PolyTimeFun Env Unary :=
  LenIntro.linF.comp ((const (LenIntro.ucoef (LenIntro.coef t κ))).pair
    ((fst.comp ePar).pair ((snd.comp (snd.comp ePar)).pair (eQ.pair eR))))

/-- The total length of a label, in unary. -/
def totLenU (t : Label) : PolyTimeFun Env Unary := catF (lenU t false) (lenU t true)

theorem envT_par (c lam n : ℕ) (T : TailoredVerifier 7) :
    (envT c lam n T).2.2.2.1 =
      (unary (kk c lam n), unary (jj c lam n), unary (2 ^ jj c lam n)) := rfl

theorem length_lenU (c lam n : ℕ) (T : TailoredVerifier 7) (t : Label) (κ : Bool) :
    (lenU t κ (envT c lam n T)).length =
      if κ then Typed.len (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) t -
        Typed.lenR (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) t
      else Typed.lenR (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) t := by
  simp only [lenU, comp_apply, pair_apply, const_apply, fst_apply, snd_apply, ePar_apply,
    eQ_apply, eR_apply, envT_par, envT_Q, envT_R]
  rw [LenIntro.length_linF]
  exact LenIntro.lin_coef _ _ _ t κ

theorem length_lenU_false (c lam n : ℕ) (T : TailoredVerifier 7) (t : Label) :
    (lenU t false (envT c lam n T)).length =
      Typed.lenR (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) t := by
  rw [length_lenU]; rfl

theorem length_totLenU (c lam n : ℕ) (T : TailoredVerifier 7) (t : Label) :
    (totLenU t (envT c lam n T)).length =
      Typed.len (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) t := by
  rw [totLenU, catF_apply, List.length_append, length_lenU, length_lenU]
  simp only [Bool.false_eq_true, ↓reduceIte]
  have := Typed.lenR_le_len (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) t
  omega

/-! ## The Pauli to auxiliary clauses -/

variable (U : ClockedUniversalMachine)

/-- `Q` zeros. -/
abbrev zD : PolyTimeFun DIn BitStr := zerosOf (eQ.comp dE)

/-- The first hiding edge's constraints (`pauliHideCons` at the first factor and its kernel
generators), role `w`. -/
def pauliHideP (w : Bool) : PolyTimeFun DIn (List BitStr) :=
  PauliHideProg.pauliHideProg.comp ((ePar.comp dE).pair
    ((kAt (CLData.factor U 0) w zD).pair (kAt (CLData.kernelGenerators U 0) w zD)))

/-- The directed clauses from a Pauli label to an auxiliary one (`Typed.pauliDir`). -/
def pauliDirP (p : Ty) (t : AuxType 7 × Bool) : PolyTimeFun DIn (List BitStr) :=
  catF (if p = .pauli .Z ∧ t.1 = .sample then
      guardOf (PauliConsProg.zGuardProg.comp ((ePar.comp dE).pair (dA.pair yb)))
        (catF ((totLenU (.inl p)).comp dE) ((totLenU (.inr t)).comp dE))
    else const [])
    (if p = .pauli .X ∧ t.1 = .hide 0 then pauliHideP U t.2 else const [])

/-- The constraints from a Pauli label to an auxiliary one (`Typed.pauliAux`). -/
def pauliAuxP (p : Ty) (t : AuxType 7 × Bool) : PolyTimeFun DIn (List BitStr) :=
  ite (atReg (GP U t) yb) (pauliDirP U p t)
    (guardOf (const false) (catF ((totLenU (.inl p)).comp dE) ((totLenU (.inr t)).comp dE)))

/-! ## The pair of questions -/

/-- The environment, the two readable answers and the two questions' bits. -/
abbrev IIn := DIn × BitStr × BitStr

def iD : PolyTimeFun IIn DIn := fst
def iX : PolyTimeFun IIn BitStr := fst.comp snd
def iY : PolyTimeFun IIn BitStr := snd.comp snd

@[simp] theorem iD_apply (i : IIn) : iD i = i.1 := rfl
@[simp] theorem iX_apply (i : IIn) : iX i = i.2.1 := rfl
@[simp] theorem iY_apply (i : IIn) : iY i = i.2.2 := rfl

/-- The number of bits of a graph view. -/
abbrev gd : ℕ := graphDim Label

/-- The content of a question: its bits after the graph view. -/
def contentOf (x : PolyTimeFun IIn BitStr) : PolyTimeFun IIn BitStr :=
  dropOf x (const (unary gd))

@[simp] theorem contentOf_apply (x : PolyTimeFun IIn BitStr) (i : IIn) :
    contentOf x i = (x i).drop gd := by
  simp [contentOf]

/-- The edge of the two graph views (the router's `selectedEdge`), by a finite table. -/
def edgeSel : PolyTimeFun IIn (Option (Label × Label)) :=
  (finiteFunction fun p : (Fin gd → 𝔽₂) × (Fin gd → 𝔽₂) =>
      DeciderProgram.selectedEdge DecisionCompiler.graph (pull graphEquiv.toEmbedding p.1)
        (pull graphEquiv.toEmbedding p.2)).comp
    (((readVector gd).comp iX).pair ((readVector gd).comp iY))

theorem edgeSel_apply (i : IIn) :
    edgeSel i = DeciderProgram.selectedEdge DecisionCompiler.graph (graphOfBits i.2.1)
      (graphOfBits i.2.2) := rfl

/-- The constraints at a pair of labels before the length check (`Typed.consRaw`). -/
def rawP : Label → Label → PolyTimeFun IIn (List BitStr)
  | .inl p, .inl q => PauliConsProg.pauliConsProg.comp ((ePar.comp (dE.comp iD)).pair
      ((eQ.comp (dE.comp iD)).pair (((const p).pair (contentOf iX)).pair
        ((const q).pair (contentOf iY)))))
  | .inl p, .inr t => (pauliAuxP U p t).comp iD
  | .inr t, .inl p => swapConsF.comp (((pauliAuxP U p t).comp (swapD.comp iD)).pair
      (((totLenU (.inr t)).comp (dE.comp iD)).pair ((totLenU (.inl p)).comp (dE.comp iD))))
  | .inr t, .inr u => (auxPairP U t u).comp iD

/-- The constraints at an edge (`Typed.consL`), none off the edges. -/
def consP : Option (Label × Label) → PolyTimeFun IIn (List BitStr)
  | none => const []
  | some (u, v) => ite (andOf (eqUOf (length.comp (dA.comp iD)) ((lenU u false).comp (dE.comp iD)))
      (eqUOf (length.comp (dB.comp iD)) ((lenU v false).comp (dE.comp iD)))) (rawP U u v) (const [])

/-- **The core of the processor**: branch on the edge. -/
def mainP : PolyTimeFun IIn (List BitStr) := choose edgeSel (consP U) (const [])

/-! ## Correctness -/

/-- The edge of a pair of detyped questions is the router's selected edge, with the contents. -/
theorem edgeOf_eq_selectedEdge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (x y : Coord Label ι → ZMod 2) :
    edgeOf DecisionCompiler.graph x y =
      (DeciderProgram.selectedEdge DecisionCompiler.graph (pull .inl x) (pull .inl y)).map
        fun uv => ((uv.1, pull .inr x), (uv.2, pull .inr y)) := by
  unfold edgeOf DeciderProgram.selectedEdge
  cases select DecisionCompiler.graph false (pull .inl x) <;>
    cases select DecisionCompiler.graph true (pull .inl y) <;> try rfl
  dsimp only
  split_ifs <;> rfl

section Correct

variable {c lam n : ℕ} (hc : 1 ≤ c) (he : Even c) (T : TailoredVerifier 7) (V : Verifier 7)
  (hT : T.IsBounded lam) (hV : V.IsBounded lam) (hn : 1 ≤ n)
  (hsamp : V.sampler.prog = T.sampler.prog)
  (hs : V.sampler.dim (2 ^ n) ≤ QQ c lam n)

include hT hV hn hsamp in
/-- **The first hiding edge's constraints.** -/
theorem pauliHideP_spec (w : Bool) (aR bR : BitStr) :
    pauliHideP U w (envT c lam n T, aR, bR) =
      PauliHide.pauliHideCons (kk c lam n) (PauliSamplerParameters.fieldBits_pos c lam n)
        (PauliSamplerParameters.fieldBits_odd he lam n) (jj c lam n) (LL V hs w)
        (regKerGens (QQ c lam n) _ (CLChecks.stageLinear (LL V hs w) 0 0)) := by
  refine Eq.trans ?_ (PauliHideProg.pauliHideProg_eq _ _ _ _ _ _)
  rw [regKerGens_toBits]
  have hf := CLData.factor_correct U V hV hn hs w (k := 0) (by omega) 0 (CLData.guard_zero V hs w 0)
  have hg := CLData.kernelGenerators_correct U V hV hn hs w (k := 0) (by omega) 0
    (CLData.guard_zero V hs w 0)
  rw [toBits_zero] at hf hg
  simp only [pauliHideP, comp_apply, pair_apply, ePar_apply, dE_apply, kAt_apply,
    ctxP_envT T V hT hsamp, zerosOf_apply, envT_par, eQ_apply, envT_Q, length_unary, hf, hg]

theorem pauliLenR_Z (k m : ℕ) :
    PauliCons.pauliLenR k m (.pauli .Z) = pauliLen m k (.pauli .Z) := by
  simp [PauliCons.pauliLenR, pauliRead]

include hT hV hn hsamp in
/-- **The directed clauses from a Pauli label to an auxiliary one.** -/
theorem pauliDirP_spec (p : Ty) (t : AuxType 7 × Bool) (aR bR : BitStr)
    (ha : aR.length = PauliCons.pauliLenR (kk c lam n) (2 ^ jj c lam n) p) :
    pauliDirP U p t (envT c lam n T, aR, bR) =
      Typed.pauliDir (kk c lam n) (PauliSamplerParameters.fieldBits_pos c lam n)
        (PauliSamplerParameters.fieldBits_odd he lam n) (jj c lam n) ((2 ^ n) ^ lam) V hs
        (regKerGens (QQ c lam n)) p t aR bR := by
  rw [pauliDirP, catF_apply]
  delta Typed.pauliDir
  congr 1
  · by_cases h : p = .pauli .Z ∧ t.1 = .sample
    · rw [if_pos h, if_pos h, guardOf_apply, catF_apply, List.length_append]
      obtain ⟨rfl, -⟩ := h
      simp only [comp_apply, pair_apply, ePar_apply, dE_apply, dA_apply, regOf_apply, dB_apply,
        envT_par, envT_Q, length_unary, length_totLenU]
      rw [PauliConsProg.zGuardProg_eq _ (PauliSamplerParameters.fieldBits_pos c lam n)
        (PauliSamplerParameters.fieldBits_odd he lam n) _ _ _ (ha.trans (pauliLenR_Z _ _))]
      rfl
    · rw [if_neg h, if_neg h]
      rfl
  · by_cases h : p = .pauli .X ∧ t.1 = .hide 0
    · rw [if_pos h, if_pos h]
      exact pauliHideP_spec U he T V hT hV hn hsamp hs t.2 aR bR
    · rw [if_neg h, if_neg h]
      rfl

include hT hV hn hsamp in
/-- **The constraints from a Pauli label to an auxiliary one.** -/
theorem pauliAuxP_spec (p : Ty) (t : AuxType 7 × Bool) (aR bR : BitStr)
    (ha : aR.length = PauliCons.pauliLenR (kk c lam n) (2 ^ jj c lam n) p)
    (hb : bR.length = auxLenR (QQ c lam n) ((2 ^ n) ^ lam) t.1) :
    pauliAuxP U p t (envT c lam n T, aR, bR) =
      Typed.pauliAux (kk c lam n) (PauliSamplerParameters.fieldBits_pos c lam n)
        (PauliSamplerParameters.fieldBits_odd he lam n) (jj c lam n) ((2 ^ n) ^ lam) T V hs
        (regKerGens (QQ c lam n)) p t aR bR := by
  have hb' : QQ c lam n ≤ bR.length := hb ▸ auxLenR_add_le t.1
  have hG := GP_envT U T V hT hV hn hsamp hs t _ (length_win_Q hb')
  delta Typed.pauliAux
  rw [pauliAuxP, PolyTimeFun.ite_apply, atReg_apply, regOf_apply, dB_apply, envT_Q,
    length_unary]
  by_cases hg : Typed.G (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) T V hs t (win bR 0 (QQ c lam n))
  · rw [if_pos (hG.2 hg), if_pos hg]
    exact pauliDirP_spec U he T V hT hV hn hsamp hs p t aR bR ha
  · rw [if_neg (fun h => hg (hG.1 h)), if_neg hg, guardOf_apply, catF_apply]
    simp only [comp_apply, dE_apply, List.length_append, length_totLenU, const_apply]
    rfl

include hc hT hV hn hsamp in
/-- **The constraints at a pair of labels**, before the length check, for readable answers of
the labels' readable lengths and contents of the sampler's dimension. -/
theorem rawP_spec (u v : Label) (aR bR xs ys : BitStr)
    (hx : (xs.drop gd).length = PauliSampler.dimension c lam n)
    (hy : (ys.drop gd).length = PauliSampler.dimension c lam n)
    (ha : aR.length = Typed.lenR (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) u)
    (hb : bR.length = Typed.lenR (kk c lam n) (jj c lam n) ((2 ^ n) ^ lam) v) :
    rawP U u v ((envT c lam n T, aR, bR), xs, ys) =
      Typed.consRaw (kk c lam n) (PauliSamplerParameters.fieldBits_pos c lam n)
        (PauliSamplerParameters.fieldBits_odd he lam n) (jj c lam n)
        (CanonicalGame.divides c hc lam n)
        ((2 ^ n) ^ lam) T V hs (regKerGens (QQ c lam n)) u v (xs.drop gd) (ys.drop gd) aR bR := by
  rcases u with p | t <;> rcases v with q | u
  · have h := PauliConsProg.pauliConsProg_eq (k := kk c lam n)
      (hk := PauliSamplerParameters.fieldBits_pos c lam n)
      (hodd := PauliSamplerParameters.fieldBits_odd he lam n) (j := jj c lam n)
      (PauliSamplerParameters.selectorBits_le_fieldBits hc lam n)
      (CanonicalGame.divides c hc lam n) p q _ _ aR bR hx hy
    simp only [PauliConsProg.inputOf] at h
    simp only [rawP, comp_apply, pair_apply, ePar_apply, eQ_apply, dE_apply, iD_apply,
      const_apply, contentOf_apply, iX_apply, iY_apply, envT_par, envT_Q]
    exact h
  · exact pauliAuxP_spec U he T V hT hV hn hsamp hs p u aR bR ha hb
  · simp only [rawP, comp_apply, pair_apply, iD_apply, swapConsF_apply, swapD_apply, dE_apply,
      length_totLenU, pauliAuxP_spec U he T V hT hV hn hsamp hs q t bR aR hb ha]
    rfl
  · exact auxPairP_spec U T V hT hV hn hsamp hs t u aR bR ha hb

include hc hT hV hn hsamp in
/-- **The core of the processor at two detyped questions**: the detyped game's constraints. -/
theorem mainP_spec (x y : Coord Label (Fin (PauliSampler.dimension c lam n)) → 𝔽₂)
    (aR bR : BitStr) :
    mainP U ((envT c lam n T, aR, bR), CL.toBits (DeciderProgram.vectorEquiv _ x),
        CL.toBits (DeciderProgram.vectorEquiv _ y)) =
      match edgeOf DecisionCompiler.graph x y with
      | some (u, v) => (Sound.tdata c hc he lam n T V hs (regKerGens (QQ c lam n))).cons u v aR bR
      | none => [] := by
  have hvx : DeciderProgram.vectorEquiv (PauliSampler.dimension c lam n) x =
      push (registerEquiv _).toEmbedding x := rfl
  have hvy : DeciderProgram.vectorEquiv (PauliSampler.dimension c lam n) y =
      push (registerEquiv _).toEmbedding y := rfl
  rw [mainP, choose_apply, edgeSel_apply, edgeOf_eq_selectedEdge, hvx, hvy,
    DeciderProgram.graphOfBits_register, DeciderProgram.graphOfBits_register]
  cases hsel : DeciderProgram.selectedEdge DecisionCompiler.graph (pull .inl x) (pull .inl y) with
  | none => rfl
  | some uv =>
    obtain ⟨u, v⟩ := uv
    simp only [consP, Option.map_some, Sound.tdata, Typed.consL, PolyTimeFun.ite_apply, andOf_apply,
      eqUOf_apply, comp_apply, length_apply, iD_apply, dA_apply, dB_apply, dE_apply,
      length_unary, length_lenU_false, Bool.and_eq_true, decide_eq_true_eq]
    split_ifs with h
    · rw [rawP_spec U hc he T V hT hV hn hsamp hs u v aR bR _ _ (by
        rw [DeciderProgram.drop_register, CL.length_toBits]) (by
        rw [DeciderProgram.drop_register, CL.length_toBits]) h.1 h.2,
        DeciderProgram.drop_register, DeciderProgram.drop_register]
    · rfl

end Correct

end MIPRE.Tailored.Intro.LpIntro

end
end


