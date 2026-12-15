-- Prove2me | Definitions.hex_71.hex_68.Def_NCTBatch249
-- name    : NCTBatch249
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T08:05:50.929057+00:00
-- url     : https://prove2.me/theorems/7168bb86-15ce-50c9-93b2-b0062a8a4505
-- title:
--   The question reduction stage for tailored verifiers
-- statement:
--   The honest strategy and the compiled linear constraints give perfect completeness. Together with the extracted-strategy bounds and the program costs, they provide the level-seven question reduction used in tailored compression.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Tailored/Intro/Inhabit.lean
--   Companion modules in the same revision include MIPRE.Background.Tailored.Intro.HonestZPC, MIPRE.Background.Tailored.Intro.LpIntro, MIPRE.Background.Tailored.Intro.LpIntroCost, MIPRE.Background.Tailored.Intro.CompleteContract.

import Definitions.hex_d5.hex_aa.Def_NCTBatch243
import Definitions.hex_48.hex_27.Def_NCTBatch212
import Definitions.hex_e7.hex_15.Def_NCTBatch247
import Definitions.hex_d4.hex_fc.Def_NCTBatch142
import Definitions.hex_16.hex_5d.Def_NCTBatch069
import Definitions.hex_1e.hex_59.Def_NCTBatch250
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_22.hex_b3.Def_NCTSof18
import Definitions.hex_e2.hex_95.Def_NCTBatch237

/- MIPRE.Background.Tailored.Intro.HonestZPC -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# ZPC completeness of the tailored question reduction: the honest strategy

Phase 3c of `planning/aldous-lyons-track.md` (issue #281). The tailored presentation of the
introspection verifier `seven` (`MIPRE.Tailored.Intro.Complete.hasPerfectZPC_tpresented`) has a
perfect permutation strategy as soon as the reference verifier's typed game `rawGame` has a
perfect PCC strategy that charges only encodable answers and whose bit observables along the
padded layout `enc` are signed permutations, diagonal at the readable bits. This file proves
that the honest strategy `HonestChain.raw` is one, for every input whose strategy has
signed-permutation answer bits, diagonal at the readable ones (the input of a tailored
verifier):

* `raw_isXBit` (`hperm`): every bit of `enc` at every typed question is a signed permutation;
* `raw_isDiag` (`hdiag`): the readable ones, below `Typed.lenR`, are diagonal;
* `raw_support` (`hsupp`): a byte answer with a nonzero projection satisfies `Complete.okT`: it
  is well formed for the layout (`Complete.OkL`), and its register satisfies the readable
  conditions (`Typed.readOK`) — the input's answer fits the cutoff, the prefix guard of Read
  and Hide, and Introspect's register is a source output.

The input is any perfect PCC strategy `RW` of the normal form verifier `W` at index `2^n` whose
answers at a question have the lengths the tailored verifier `V` assigns to it and whose answer
bits are signed permutations, diagonal below the readable length (`honest_zpc`). `inputSync`
is such a strategy, built by `lem:zpc-pcc` from a permutation strategy of `V`
(`PermStrategy.toSync`, extended by zero to the answers of `V.ofTNFV U`), and `inputSyncT` is
the same strategy on the game of `V.ofTNFVT U`, which is that of `V.ofTNFV U`
(`honest_zpc_ofTNFVT`).
-/

noncomputable section

namespace MIPRE.Tailored.Intro.HonestChain

open Cost MIPRE.CL MIPRE.Introspection MIPRE.Introspection.CanonicalGame
open MIPRE.Introspection.DecisionCompiler MIPRE.Introspection.SourceCompiler
open MIPRE.Introspection.PauliSamplerParameters MIPRE.Introspection.AnswerParser
open scoped Kronecker

set_option linter.unusedSectionVars false

attribute [local instance] power_neZero

variable {c : ℕ} (W : Verifier 7) {lam n : ℕ}
  (RW : SyncStrategy (W.game (2 ^ n) ((2 ^ n) ^ lam)).doubled)
  (he : Even c) (hs : W.sampler.dim (2 ^ n) ≤ registerBits c lam n)
  (V : TailoredVerifier 7) (hc : 2 ≤ c)
  (hlen : ∀ p a, RW.P.M p a ≠ 0 →
    a.1.length = V.lenOf (2 ^ n) (toBits p.2) false + V.lenOf (2 ^ n) (toBits p.2) true)
  (hX : ∀ p j, IsXBit (RW.P.M p) fun a => a.1.getD j false)
  (hZ : ∀ p j, j < V.lenOf (2 ^ n) (toBits p.2) false →
    IsZBit (RW.P.M p) fun a => a.1.getD j false)

theorem pauliRead_eq_true {T : QLD.Ty} (h : pauliRead T = true) : T = .pauli .Z := by
  cases T <;> simp_all [pauliRead]
  rename_i W
  cases W <;> simp_all

include hlen hX hZ in
/-- **Every bit of the honest measurement at a typed question is a signed permutation, and the
readable ones are diagonal.** -/
theorem canonical_bits (q : Bool × CL.Detyping.Question DecisionKernel.Label
      (Fin (PauliSampler.dimension c lam n))) (i : ℕ) :
    IsXBit ((canonical W RW (one_le_c hc) he hs).P.M q)
      (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) q.2.1 i) ∧
    (i < Typed.lenR (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) q.2.1 →
      IsZBit ((canonical W RW (one_le_c hc) he hs).P.M q)
        (fbit hc ((2 ^ n) ^ lam) (srcSplitR V W hs) q.2.1 i)) := by
  rcases q with ⟨w', p | ⟨t, w⟩, z⟩
  · refine ⟨isXBit_canonical_pauli W RW _ he hs hc _ _ w' p z i, fun hi => ?_⟩
    simp only [Typed.lenR, PauliCons.pauliLenR] at hi
    split_ifs at hi with hp
    · rw [pauliRead_eq_true hp]
      exact isZBit_canonical_pauliZ W RW _ he hs hc _ _ w' z i
    · omega
  · cases t with
    | introspect => exact bits_introspect W RW he hs V hc hlen hX hZ w' w z i
    | sample => exact bits_sample W RW he hs V hc hlen hX hZ w' w z i
    | read => exact bits_read W RW he hs V hc hlen hX hZ w' w z i
    | hide k => exact bits_hide W RW he hs V hc w' k w z i

/-! ## The honest strategy of the typed game -/

section Raw

variable (U : ClockedUniversalMachine) (hW : W.IsBounded lam) (hn : 1 ≤ n)

theorem bitObs_mergeAnswersByQuestion {X A B : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {G : SynchronousGame X A} (S : SyncStrategy G)
    (H : SynchronousGame X B) (f : X → A → B) (x : X) (g : B → Bool) :
    pvmObs ((S.mergeAnswersByQuestion H f).P.M x) (fun b => bitSign (g b)) =
      bitObs (S.P.M x) (g ∘ f x) :=
  bitObs_merge (S.P.M x) (f x) g

include hlen hX hZ in
/-- **`hperm`: every bit of the padded layout is a signed permutation observable of the honest
strategy.** -/
theorem raw_isXBit (q : Bool × CL.Detyping.Question DecisionKernel.Label
      (Fin (PauliSampler.dimension c lam n))) (i : ℕ) :
    IsSignedPerm (pvmObs ((raw W RW hc he U hW hn).P.M q) fun a =>
      bitSign ((Complete.encT V W c lam (dim_le W c hc hW hn) q.2 a).getD i false)) := by
  have h := (canonical_bits W RW he (dim_le W c hc hW hn) V hc hlen hX hZ q i).1
  have e := bitObs_mergeAnswersByQuestion
    (canonical W RW (one_le_c hc) he (dim_le W c hc hW hn))
    (rawGame c (one_le_c hc) he U (W.sampler.prog, W.decider.prog) lam n).doubled
    (fun _ a => CanonicalComplete.encodeAnswer c hc lam n a) q
    (fun b => (Complete.encT V W c lam (dim_le W c hc hW hn) q.2 b).getD i false)
  exact (congrArg IsSignedPerm e).mpr h

include hlen hX hZ in
/-- **`hdiag`: the readable bits are diagonal.** -/
theorem raw_isDiag (q : Bool × CL.Detyping.Question DecisionKernel.Label
      (Fin (PauliSampler.dimension c lam n))) (i : ℕ)
    (hi : i < Typed.lenR (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) q.2.1) :
    (pvmObs ((raw W RW hc he U hW hn).P.M q) fun a =>
      bitSign ((Complete.encT V W c lam (dim_le W c hc hW hn) q.2 a).getD i false)).IsDiag := by
  have h := ((canonical_bits W RW he (dim_le W c hc hW hn) V hc hlen hX hZ q i).2 hi).2
  have e := bitObs_mergeAnswersByQuestion
    (canonical W RW (one_le_c hc) he (dim_le W c hc hW hn))
    (rawGame c (one_le_c hc) he U (W.sampler.prog, W.decider.prog) lam n).doubled
    (fun _ a => CanonicalComplete.encodeAnswer c hc lam n a) q
    (fun b => (Complete.encT V W c lam (dim_le W c hc hW hn) q.2 b).getD i false)
  exact (congrArg Matrix.IsDiag e).mpr h

end Raw

/-! ## The support -/

section Support

theorem mergeAnswersByQuestion_ne_zero {X A B : Type*} [Fintype X] [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] {G : SynchronousGame X A} (S : SyncStrategy G)
    (H : SynchronousGame X B) (f : X → A → B) (x : X) (b : B)
    (h : (S.mergeAnswersByQuestion H f).P.M x b ≠ 0) : ∃ a, f x a = b ∧ S.P.M x a ≠ 0 := by
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨a, (Finset.mem_filter.1 ha).2, hne⟩

theorem length_answerBits {k m d : ℕ} (E : SAT.BinField k) (q : QLD.Question E.carrier m)
    (a : QLD.Answer E.carrier m d) (h : q.fmtOk a = true) :
    (QLD.PauliAnswerProgram.answerBits E a).length =
      QLD.PauliAnswerProgram.count q.ty m d * QLD.PauliAnswerProgram.width q.ty k := by
  unfold QLD.PauliAnswerProgram.answerBits
  rw [List.length_flatten, List.map_congr_left
    (QLD.PauliAnswerProgram.answerRows_width E q a h), List.map_const', List.sum_replicate,
    QLD.PauliAnswerProgram.answerRows_length E q a h, smul_eq_mul]

theorem binaryDecode_ty {F : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    {m t : ℕ} (π : F ≃ F) (b : Module.Basis (Fin t) (ZMod 2) F) (T : QLD.Ty)
    (x : Fin ((3 * m + 3) * t) → ZMod 2) :
    (QLD.PauliCL.ExplicitSeed.binaryDecode π b T x).ty = T := by
  cases T <;> rfl

/-- The binary operator at a Pauli label vanishes off the Pauli answers. -/
theorem op_inl_eq_zero {F A : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
    [Fintype A] [DecidableEq A] {m d ℓ t : ℕ} [NeZero m]
    (L : Bool → CL.CLFun (ZMod 2) (BinaryComplete.Coord m t) ℓ)
    (D : BinaryComplete.Seed m t → BinaryComplete.Seed m t → A → A → Bool)
    (R : SyncStrategy (Honest.sourceGame L D).doubled) (hm : m ∣ Fintype.card F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (T : QLD.Ty) (x : Fin ((3 * m + 3) * t) → ZMod 2) (a : BinaryComplete.Answer F A m t d)
    (ha : ∀ p, a ≠ .pauli p) : BinaryComplete.op L D R hm b hL (.inl T, x) a = 0 := by
  cases a with
  | pauli p => exact absurd rfl (ha p)
  | _ => rfl

variable (hc1 : 1 ≤ c)

set_option maxHeartbeats 1000000 in
/-- At a Pauli label the honest measurement charges only Pauli answers. -/
theorem canonical_pauli_shape (w' : Bool) (T : QLD.Ty)
    (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (a : CanonicalComplete.Answer c lam n)
    (ha : (canonical W RW hc1 he hs).P.M (w', (.inl T, z)) a ≠ 0) :
    ∃ x, a = .pauli x := by
  by_contra hn
  push Not at hn
  apply ha
  rw [canonical_M]
  generalize hq : ExplicitGame.questionEquiv (permutation c lam n) (basis c he lam n)
    (.inl T, z) = q'
  obtain ⟨p', x⟩ := q'
  have hp' : p' = .inl T := (congrArg Prod.fst hq).symm
  subst hp'
  rw [op_inl_eq_zero (family W hs) (decider W hs) (reindexed W RW hs) (divides c hc1 lam n)
    (basis c he lam n) (family_supported W hs) T x _ ?_]
  · ext
    rfl
  intro p h
  cases a with
  | pauli x => exact hn x rfl
  | _ => cases h

theorem canonical_aux_ne_zero (w' : Bool) (t : AuxType 7 × Bool)
    (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (a : CanonicalComplete.Answer c lam n)
    (ha : (canonical W RW hc1 he hs).P.M (w', (.inr t, z)) a ≠ 0) :
    Honest.auxOp (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
      (family W hs) (decider W hs) (reindexed W RW hs) (family_supported W hs) t
      (AuxiliaryQuotient.answerEquiv (numbering c lam n) a) ≠ 0 := by
  intro h0
  apply ha
  rw [canonical_M]
  change ((Honest.auxOp (PA := QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)
      (family W hs) (decider W hs) (reindexed W RW hs) (family_supported W hs) t
      (AuxiliaryQuotient.answerEquiv (numbering c lam n) a)) ⊗ₖ
        (1 : Matrix (Fin 2) (Fin 2) ℂ)).submatrix _ _ = 0
  rw [h0, Matrix.zero_kronecker]
  rfl

end Support

/-! ### The honest auxiliary measurements' support -/

section AuxSupport

variable {ι A PA : Type*} [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A] [Fintype PA]
  {ℓ : ℕ} (L : Bool → CL.CLFun 𝔽₂ ι ℓ) (D : (ι → 𝔽₂) → (ι → 𝔽₂) → A → A → Bool)
  (R : SyncStrategy (Honest.sourceGame L D).doubled)

theorem parsedCoreOp_support (t : Honest.CoreType) (b : ParsedAnswer (ι → 𝔽₂) A PA)
    (h : Honest.parsedCoreOp L D R t b ≠ 0) :
    ∃ y α, b = .pair y α ∧ R.P.M (t.2, Honest.originalQuestion L t y) α ≠ 0 := by
  cases b with
  | pair y α =>
    refine ⟨y, α, rfl, fun h0 => h ?_⟩
    change Introspection.readout _ _ ⊗ₖ R.P.M (t.2, Honest.originalQuestion L t y) α = 0
    rw [h0, Matrix.kronecker_zero]
  | _ => exact absurd rfl h

theorem parsedReadOp_support (w : Bool) (hL : (L w).SupportedOn Finset.univ)
    (b : ParsedAnswer (ι → 𝔽₂) A PA) (h : Honest.parsedReadOp L D R w hL b ≠ 0) :
    ∃ y yp α, b = .read y yp α ∧ R.P.M (w, y) α ≠ 0 := by
  cases b with
  | read y yp α =>
    refine ⟨y, yp, α, rfl, fun h0 => h ?_⟩
    change Honest.readOp (L w) hL (y, yp) ⊗ₖ R.P.M (w, y) α = 0
    rw [h0, Matrix.kronecker_zero]
  | _ => exact absurd rfl h

theorem parsedHideOp_support (w : Bool) (k : ℕ) (hL : (L w).SupportedOn Finset.univ)
    (b : ParsedAnswer (ι → 𝔽₂) A PA) (h : Honest.parsedHideOp L D R w k hL b ≠ 0) :
    ∃ y yp x, b = .hide y yp x := by
  cases b with
  | hide y yp x => exact ⟨y, yp, x, rfl⟩
  | _ => exact absurd rfl h

end AuxSupport

/-! ### The support of the honest strategy, label by label -/

section CanonicalSupport

theorem srcSplitL_eq (t : AuxType 7 × Bool) (ht : t.1 ≠ .sample)
    (y : Fin (registerBits c lam n) → 𝔽₂) :
    srcSplitL V W hs t (toBits y) =
      V.lenOf (2 ^ n) (toBits (pull (AuxiliaryProgram.firstEmbedding hs) y)) true := by
  obtain ⟨t, w⟩ := t
  cases t <;> simp_all [srcSplitL, srcQuestion]

theorem srcSplitL_sample (w : Bool) (y : Fin (registerBits c lam n) → 𝔽₂) :
    srcSplitL V W hs (.sample, w) (toBits y) =
      V.lenOf (2 ^ n) (toBits (pull (AuxiliaryProgram.firstEmbedding hs)
        ((AuxiliaryDecision.padded W hs w).eval y))) true := by
  simp [srcSplitL, srcQuestion]

theorem srcSplitR_symm (t : AuxType 7 × Bool) (ht : t.1 ≠ .sample)
    (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    srcSplitR (Q := Typed.Q (fieldBits c lam n) (selectorBits c lam n)) V W hs t
      (toBits ((reindexEquiv (numbering c lam n)).symm y)) =
      V.lenOf (2 ^ n) (toBits (pull (AuxiliaryProgram.firstEmbedding hs)
        ((reindexEquiv (numbering c lam n)).symm y))) false :=
  srcSplitR_eq W hs V t ht _

theorem srcSplitL_symm (t : AuxType 7 × Bool) (ht : t.1 ≠ .sample)
    (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    srcSplitL (Q := Typed.Q (fieldBits c lam n) (selectorBits c lam n)) V W hs t
      (toBits ((reindexEquiv (numbering c lam n)).symm y)) =
      V.lenOf (2 ^ n) (toBits (pull (AuxiliaryProgram.firstEmbedding hs)
        ((reindexEquiv (numbering c lam n)).symm y))) true :=
  srcSplitL_eq W hs V t ht _

theorem encodeAnswer_pair (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n))
    (α : Verifier.Answers ((2 ^ n) ^ lam)) :
    (CanonicalComplete.encodeAnswer c hc lam n
      ((AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm (.pair y α))).1 =
      pairBits (toBits ((reindexEquiv (numbering c lam n)).symm y)) α.1 := rfl

theorem take_enc_pair {t : AuxType 7 × Bool} (ht : t.1 = .introspect ∨ t.1 = .sample)
    {y α : BitStr} (hy : y.length = registerBits c lam n) :
    win (enc (registerBits c lam n) ((2 ^ n) ^ lam) (srcSplitR V W hs) (P := QLD.Ty) (.inr t)
      (pairBits y α)) 0 (Typed.Q (fieldBits c lam n) (selectorBits c lam n)) = y := by
  have hy' : y.length = Typed.Q (fieldBits c lam n) (selectorBits c lam n) := hy
  rw [enc_pair ht hy, List.append_assoc, win, List.drop_zero, hy'.symm, List.take_left]

include hlen in
/-- **The support at an Introspect label.** -/
theorem support_introspect (w' w : Bool) (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (a : CanonicalComplete.Answer c lam n)
    (ha : (canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.introspect, w), z)) a ≠ 0) :
    Complete.OkL (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs
        (.inr (.introspect, w))
        (CanonicalComplete.encodeAnswer c hc lam n a).1 ∧
      Typed.readOK (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs
        (.inr (.introspect, w))
        (enc (P := QLD.Ty) (registerBits c lam n)
        ((2 ^ n) ^ lam)
        (srcSplitR V W hs) (.inr (.introspect, w))
        (CanonicalComplete.encodeAnswer c hc lam n a).1) := by
  have h1 := canonical_aux_ne_zero W RW he hs (one_le_c hc) w' (.introspect, w) z a ha
  obtain ⟨y', α, hb, hM⟩ := parsedCoreOp_support (family W hs) (decider W hs)
    (reindexed W RW hs) (false, w) _ h1
  have ha' : a = (AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm (.pair y' α) := by
    rw [← hb]
    exact (Equiv.symm_apply_apply _ a).symm
  subst ha'
  have hM' : RW.P.M (w, pull (AuxiliaryProgram.firstEmbedding hs)
      ((reindexEquiv (numbering c lam n)).symm y')) α ≠ 0 := hM
  have hl := hlen _ α hM'
  have hα := α.2
  have hR := srcSplitR_symm W hs V (.introspect, w) (by simp) y'
  have hL := srcSplitL_symm W hs V (.introspect, w) (by simp) y'
  have hR' := lenOf_le W RW V hlen (w, pull (AuxiliaryProgram.firstEmbedding hs)
    ((reindexEquiv (numbering c lam n)).symm y')) false
  have hL' := lenOf_le W RW V hlen (w, pull (AuxiliaryProgram.firstEmbedding hs)
    ((reindexEquiv (numbering c lam n)).symm y')) true
  dsimp only at hl hR' hL'
  rw [encodeAnswer_pair hc]
  refine ⟨⟨_, α.1, rfl, length_toBits_symm _, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [Typed.sR, Typed.sL]; omega
  · dsimp only [Typed.sR, Typed.sL]; omega
  · dsimp only [Typed.sR, Typed.sL]; omega
  · have ht := take_enc_pair W hs V (Or.inl rfl) (length_toBits_symm y') (α := α.1)
      (t := (.introspect, w))
    refine ⟨?_, trivial, fun _ => ?_⟩
    · show Typed.sR (fieldBits c lam n) (selectorBits c lam n) V W hs _ _ +
          Typed.sL (fieldBits c lam n) (selectorBits c lam n) V W hs _ _ ≤ _
      rw [ht]
      dsimp only [Typed.sR, Typed.sL]
      omega
    · rw [ht]
      exact AuxiliaryDecision.sourceOutput_of_attained W hs w _
        (canonical_introspect W RW (one_le_c hc) he hs w' w z _ α ha)

theorem srcSplitR_sample_symm (w : Bool)
    (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    srcSplitR (Q := Typed.Q (fieldBits c lam n) (selectorBits c lam n)) V W hs (.sample, w)
      (toBits ((reindexEquiv (numbering c lam n)).symm y)) =
      V.lenOf (2 ^ n) (toBits (pull (AuxiliaryProgram.firstEmbedding hs)
        ((AuxiliaryDecision.padded W hs w).eval ((reindexEquiv (numbering c lam n)).symm y))))
        false :=
  srcSplitR_sample W hs V w _

theorem srcSplitL_sample_symm (w : Bool)
    (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    srcSplitL (Q := Typed.Q (fieldBits c lam n) (selectorBits c lam n)) V W hs (.sample, w)
      (toBits ((reindexEquiv (numbering c lam n)).symm y)) =
      V.lenOf (2 ^ n) (toBits (pull (AuxiliaryProgram.firstEmbedding hs)
        ((AuxiliaryDecision.padded W hs w).eval ((reindexEquiv (numbering c lam n)).symm y))))
        true :=
  srcSplitL_sample W hs V w _

include hlen in
/-- **The support at a Sample label.** -/
theorem support_sample (w' w : Bool) (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (a : CanonicalComplete.Answer c lam n)
    (ha : (canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.sample, w), z)) a ≠ 0) :
    Complete.OkL (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs
        (.inr (.sample, w))
        (CanonicalComplete.encodeAnswer c hc lam n a).1 ∧
      Typed.readOK (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs
        (.inr (.sample, w))
        (enc (P := QLD.Ty) (registerBits c lam n)
        ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.sample, w))
        (CanonicalComplete.encodeAnswer c hc lam n a).1) := by
  have h1 := canonical_aux_ne_zero W RW he hs (one_le_c hc) w' (.sample, w) z a ha
  obtain ⟨y', α, hb, hM⟩ := parsedCoreOp_support (family W hs) (decider W hs)
    (reindexed W RW hs) (true, w) _ h1
  have ha' : a = (AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm (.pair y' α) := by
    rw [← hb]
    exact (Equiv.symm_apply_apply _ a).symm
  subst ha'
  have hM' : RW.P.M (w, pull (AuxiliaryProgram.firstEmbedding hs)
      ((reindexEquiv (numbering c lam n)).symm ((family W hs w).eval y'))) α ≠ 0 := hM
  have hM'' : RW.P.M (w, pull (AuxiliaryProgram.firstEmbedding hs)
      ((AuxiliaryDecision.padded W hs w).eval ((reindexEquiv (numbering c lam n)).symm y'))) α
        ≠ 0 := by
    rw [← family_eval_symm]
    exact hM'
  have hl := hlen _ α hM''
  have hα := α.2
  have hR := srcSplitR_sample_symm W hs V w y'
  have hL := srcSplitL_sample_symm W hs V w y'
  have hR' := lenOf_le W RW V hlen (w, pull (AuxiliaryProgram.firstEmbedding hs)
    ((AuxiliaryDecision.padded W hs w).eval ((reindexEquiv (numbering c lam n)).symm y'))) false
  have hL' := lenOf_le W RW V hlen (w, pull (AuxiliaryProgram.firstEmbedding hs)
    ((AuxiliaryDecision.padded W hs w).eval ((reindexEquiv (numbering c lam n)).symm y'))) true
  dsimp only at hl hR' hL'
  rw [encodeAnswer_pair hc]
  refine ⟨⟨_, α.1, rfl, length_toBits_symm _, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [Typed.sR, Typed.sL]; omega
  · dsimp only [Typed.sR, Typed.sL]; omega
  · dsimp only [Typed.sR, Typed.sL]; omega
  · have ht := take_enc_pair W hs V (Or.inr rfl) (length_toBits_symm y') (α := α.1)
      (t := (.sample, w))
    refine ⟨?_, trivial, fun h => absurd h (by simp)⟩
    show Typed.sR (fieldBits c lam n) (selectorBits c lam n) V W hs _ _ +
        Typed.sL (fieldBits c lam n) (selectorBits c lam n) V W hs _ _ ≤ _
    rw [ht]
    dsimp only [Typed.sR, Typed.sL]
    omega

theorem take_enc_read (w : Bool) {y yp α : BitStr} (hy : y.length = registerBits c lam n)
    (hyp : yp.length = registerBits c lam n) :
    win (enc (registerBits c lam n) ((2 ^ n) ^ lam) (srcSplitR V W hs) (P := QLD.Ty)
      (.inr (.read, w)) (tripleBits y yp α)) 0
        (Typed.Q (fieldBits c lam n) (selectorBits c lam n)) = y := by
  have hy' : y.length = Typed.Q (fieldBits c lam n) (selectorBits c lam n) := hy
  simp only [enc, tripleParts_tripleBits _ y yp α hy hyp]
  rw [List.append_assoc, win, List.drop_zero, hy'.symm, List.take_left]

theorem take_enc_hide (k : Fin 7) (w : Bool) {y yp x : BitStr}
    (hy : y.length = registerBits c lam n) (hyp : yp.length = registerBits c lam n) :
    win (enc (registerBits c lam n) ((2 ^ n) ^ lam) (srcSplitR V W hs) (P := QLD.Ty)
      (.inr (.hide k, w)) (tripleBits y yp x)) 0
        (Typed.Q (fieldBits c lam n) (selectorBits c lam n)) = y := by
  have hy' : y.length = Typed.Q (fieldBits c lam n) (selectorBits c lam n) := hy
  simp only [enc, tripleParts_tripleBits _ y yp x hy hyp]
  rw [win, List.drop_zero, hy'.symm, List.take_left]

theorem ofBits_toBits_symm (y : BinaryComplete.Seed (registerPower c lam n) (fieldBits c lam n)) :
    ofBits (Typed.Q (fieldBits c lam n) (selectorBits c lam n))
      (toBits ((reindexEquiv (numbering c lam n)).symm y)) =
      (reindexEquiv (numbering c lam n)).symm y :=
  ofBits_toBits _

include hlen in
/-- **The support at a Read label.** -/
theorem support_read (w' w : Bool) (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (a : CanonicalComplete.Answer c lam n)
    (ha : (canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.read, w), z)) a ≠ 0) :
    Complete.OkL (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs (.inr (.read, w))
        (CanonicalComplete.encodeAnswer c hc lam n a).1 ∧
      Typed.readOK (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs
        (.inr (.read, w))
        (enc (P := QLD.Ty) (registerBits c lam n)
        ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.read, w))
        (CanonicalComplete.encodeAnswer c hc lam n a).1) := by
  have hpre := canonical_prefixGuard W RW (one_le_c hc) he hs _ a ha
  have h1 := canonical_aux_ne_zero W RW he hs (one_le_c hc) w' (.read, w) z a ha
  obtain ⟨y', yp', α, hb, hM⟩ := parsedReadOp_support (family W hs) (decider W hs)
    (reindexed W RW hs) w (family_supported W hs w) _ h1
  have ha' : a =
      (AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm (.read y' yp' α) := by
    rw [← hb]
    exact (Equiv.symm_apply_apply _ a).symm
  subst ha'
  have hM' : RW.P.M (w, pull (AuxiliaryProgram.firstEmbedding hs)
      ((reindexEquiv (numbering c lam n)).symm y')) α ≠ 0 := hM
  have hl := hlen _ α hM'
  have hα := α.2
  have hR := srcSplitR_symm W hs V (.read, w) (by simp) y'
  have hL := srcSplitL_symm W hs V (.read, w) (by simp) y'
  have hR' := lenOf_le W RW V hlen (w, pull (AuxiliaryProgram.firstEmbedding hs)
    ((reindexEquiv (numbering c lam n)).symm y')) false
  have hL' := lenOf_le W RW V hlen (w, pull (AuxiliaryProgram.firstEmbedding hs)
    ((reindexEquiv (numbering c lam n)).symm y')) true
  dsimp only at hl hR' hL'
  rw [encodeAnswer_read hc]
  refine ⟨⟨_, _, α.1, rfl, length_toBits_symm _, length_toBits_symm _, ?_, ?_, ?_⟩, ?_⟩
  · dsimp only [Typed.sR, Typed.sL]; omega
  · dsimp only [Typed.sR, Typed.sL]; omega
  · dsimp only [Typed.sR, Typed.sL]; omega
  · have ht := take_enc_read W hs V w (length_toBits_symm y') (length_toBits_symm yp')
      (α := α.1)
    refine ⟨?_, ?_, fun h => absurd h (by simp)⟩
    · show Typed.sR (fieldBits c lam n) (selectorBits c lam n) V W hs _ _ +
          Typed.sL (fieldBits c lam n) (selectorBits c lam n) V W hs _ _ ≤ _
      rw [ht]
      dsimp only [Typed.sR, Typed.sL]
      omega
    · show Typed.prefixOK (fieldBits c lam n) (selectorBits c lam n) W hs (.read, w) _
      rw [ht]
      show ∃ x, _ = _
      rw [ofBits_toBits_symm]
      exact hpre

/-- **The support at a Hide label.** -/
theorem support_hide (w' : Bool) (k : Fin 7) (w : Bool)
    (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂) (a : CanonicalComplete.Answer c lam n)
    (ha : (canonical W RW (one_le_c hc) he hs).P.M (w', (.inr (.hide k, w), z)) a ≠ 0) :
    Complete.OkL (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs
        (.inr (.hide k, w))
        (CanonicalComplete.encodeAnswer c hc lam n a).1 ∧
      Typed.readOK (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs
        (.inr (.hide k, w))
        (enc (P := QLD.Ty) (registerBits c lam n)
        ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inr (.hide k, w))
        (CanonicalComplete.encodeAnswer c hc lam n a).1) := by
  have hpre := canonical_prefixGuard W RW (one_le_c hc) he hs _ a ha
  have h1 := canonical_aux_ne_zero W RW he hs (one_le_c hc) w' (.hide k, w) z a ha
  obtain ⟨y', yp', x', hb⟩ := parsedHideOp_support (family W hs) (decider W hs)
    (reindexed W RW hs) w k.val (family_supported W hs w) _ h1
  have ha' : a =
      (AuxiliaryQuotient.answerEquiv (numbering c lam n)).symm (.hide y' yp' x') := by
    rw [← hb]
    exact (Equiv.symm_apply_apply _ a).symm
  subst ha'
  rw [encodeAnswer_hide hc]
  refine ⟨⟨_, _, _, rfl, length_toBits_symm _, length_toBits_symm _, length_toBits_symm _⟩, ?_⟩
  have ht := take_enc_hide W hs V k w (length_toBits_symm y') (length_toBits_symm yp')
    (x := toBits ((reindexEquiv (numbering c lam n)).symm x'))
  refine ⟨trivial, ?_, fun h => absurd h (by simp)⟩
  show Typed.prefixOK (fieldBits c lam n) (selectorBits c lam n) W hs (.hide k, w) _
  rw [ht]
  show ∃ x, _ = _
  rw [ofBits_toBits_symm]
  exact hpre

/-- **The support at a Pauli label.** -/
theorem support_pauli (w' : Bool) (T : QLD.Ty) (z : Fin (PauliSampler.dimension c lam n) → 𝔽₂)
    (a : CanonicalComplete.Answer c lam n)
    (ha : (canonical W RW (one_le_c hc) he hs).P.M (w', (.inl T, z)) a ≠ 0) :
    Complete.OkL (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs (.inl T)
        (CanonicalComplete.encodeAnswer c hc lam n a).1 ∧
      Typed.readOK (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs (.inl T)
        (enc (P := QLD.Ty) (registerBits c lam n)
        ((2 ^ n) ^ lam) (srcSplitR V W hs) (.inl T)
        (CanonicalComplete.encodeAnswer c hc lam n a).1) := by
  obtain ⟨x, rfl⟩ := canonical_pauli_shape W RW he hs (one_le_c hc) w' T z a ha
  have hf := canonical_pauli_format W RW (one_le_c hc) he hs w' T z x ha
  refine ⟨?_, trivial⟩
  show (QLD.PauliAnswerProgram.answerBits (field c lam n) x).length = _
  rw [length_answerBits _ _ x hf]
  cases T <;> rfl

include hlen in
/-- **The support of the honest strategy of the guarded game.** -/
theorem canonical_support (q : Bool × CL.Detyping.Question DecisionKernel.Label
      (Fin (PauliSampler.dimension c lam n))) (a : CanonicalComplete.Answer c lam n)
    (ha : (canonical W RW (one_le_c hc) he hs).P.M q a ≠ 0) :
    Complete.OkL (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs q.2.1
        (CanonicalComplete.encodeAnswer c hc lam n a).1 ∧
      Typed.readOK (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) V W hs q.2.1
        (enc (P := QLD.Ty) (registerBits c lam n) ((2 ^ n) ^ lam)
        (srcSplitR V W hs) q.2.1 (CanonicalComplete.encodeAnswer c hc lam n a).1) := by
  rcases q with ⟨w', p | ⟨t, w⟩, z⟩
  · exact support_pauli W RW he hs V hc w' p z a ha
  · cases t with
    | introspect => exact support_introspect W RW he hs V hc hlen w' w z a ha
    | sample => exact support_sample W RW he hs V hc hlen w' w z a ha
    | read => exact support_read W RW he hs V hc hlen w' w z a ha
    | hide k => exact support_hide W RW he hs V hc w' k w z a ha

end CanonicalSupport

section RawSupport

variable (U : ClockedUniversalMachine) (hW : W.IsBounded lam) (hn : 1 ≤ n)

include hlen in
/-- **`hsupp`: the honest strategy of the typed game charges only well-formed byte answers
whose registers satisfy the readable conditions.** -/
theorem raw_support (q : Bool × CL.Detyping.Question DecisionKernel.Label
      (Fin (PauliSampler.dimension c lam n))) (a : Verifier.Answers (outerBound c lam n))
    (ha : (raw W RW hc he U hW hn).P.M q a ≠ 0) :
    Complete.okT V W c lam (dim_le W c hc hW hn) q.2 a := by
  obtain ⟨a', rfl, ha'⟩ := mergeAnswersByQuestion_ne_zero
    (canonical W RW (one_le_c hc) he (dim_le W c hc hW hn))
    (rawGame c (one_le_c hc) he U (W.sampler.prog, W.decider.prog) lam n).doubled
    (fun _ a => CanonicalComplete.encodeAnswer c hc lam n a) q a ha
  exact canonical_support W RW he (dim_le W c hc hW hn) V hc hlen q a' ha'

end RawSupport

end MIPRE.Tailored.Intro.HonestChain

/-! ## The input: a permutation strategy of the tailored verifier -/

namespace MIPRE.Tailored.Intro.HonestChain

open Cost MIPRE.CL

section Input

variable (V : TailoredVerifier 7) (U : UniversalMachine) {n T : ℕ}
  (hT : (V.tgame (2 ^ n)).maxLen ≤ T) (SV : PermStrategy (V.tgame (2 ^ n)).doubled)

/-- **The input's strategy** (`lem:zpc-pcc`): the measurements of a permutation strategy of the
doubled tailored game on answer strings (`PermStrategy.toSync`), extended by zero to the answers
of the normal form verifier `V.ofTNFV U`. -/
noncomputable def inputSync : SyncStrategy ((V.ofTNFV U).game (2 ^ n) T).doubled :=
  SV.toSync.extend _ (Verifier.Answers.castLE hT)

theorem inputSync_isPCC : (inputSync V U hT SV).IsPCC :=
  SV.toSync.isPCC_extend SV.isPCC_toSync _ _ fun _ _ => rfl

theorem inputSync_value (h : SV.value = 1) : (inputSync V U hT SV).value = 1 := by
  have hD : ∀ (p q : Bool × V.Questions (2 ^ n)) (a b : Verifier.Answers (V.tgame (2 ^ n)).maxLen),
      ((V.ofTNFV U).game (2 ^ n) T).doubled.D p q (Verifier.Answers.castLE hT a)
        (Verifier.Answers.castLE hT b) = (V.tgame (2 ^ n)).toGame.doubled.D p q a b := by
    intro p q a b
    change (if p.1 = false ∧ q.1 = true then ((V.ofTNFV U).game (2 ^ n) T).D p.2 q.2 _ _
      else false) = (if p.1 = false ∧ q.1 = true then (V.tgame (2 ^ n)).toGame.D p.2 q.2 a b
      else false)
    split_ifs
    · exact V.ofTNFV_game_D U hT p.2 q.2 a b
    · rfl
  exact (SV.toSync.value_extend _ (Verifier.Answers.castLE hT) (fun _ _ => rfl) hD).trans
    (by rw [SV.value_toSync, h])

theorem inputSync_M (p : Bool × V.Questions (2 ^ n)) :
    (inputSync V U hT SV).P.M p =
      Function.extend (Verifier.Answers.castLE hT) (SV.ansProj (V.tgame (2 ^ n)).maxLen p) 0 :=
  rfl

/-- **The input's answers have the tailored verifier's lengths.** -/
theorem inputSync_len (p : Bool × V.Questions (2 ^ n)) (a : Verifier.Answers T)
    (ha : (inputSync V U hT SV).P.M p a ≠ 0) :
    a.1.length = V.lenOf (2 ^ n) (toBits p.2) false + V.lenOf (2 ^ n) (toBits p.2) true := by
  rw [inputSync_M] at ha
  by_cases h : ∃ a₀, Verifier.Answers.castLE hT a₀ = a
  · obtain ⟨a₀, rfl⟩ := h
    rw [(Verifier.Answers.castLE hT).injective.extend_apply] at ha
    unfold PermStrategy.ansProj at ha
    split_ifs at ha with hl
    · exact hl
    · exact absurd rfl ha
  · exact absurd (Function.extend_apply' _ _ _ h) ha

/-- **The input's answer bits are signed permutations, diagonal below the readable length.** -/
theorem inputSync_bit (p : Bool × V.Questions (2 ^ n)) (j : ℕ) :
    IsXBit ((inputSync V U hT SV).P.M p) (fun a => a.1.getD j false) ∧
      (j < V.lenOf (2 ^ n) (toBits p.2) false →
        IsZBit ((inputSync V U hT SV).P.M p) (fun a => a.1.getD j false)) := by
  have hle := (V.tgame (2 ^ n)).len_le_maxLen p.2
  have e : bitObs ((inputSync V U hT SV).P.M p) (fun a => a.1.getD j false) =
      encObs (SV.ansProj (V.tgame (2 ^ n)).maxLen p)
        (fun a (_ : Fin 1) => a.1.getD j false) 0 := by
    rw [inputSync_M]
    exact bitObs_extend _ (Verifier.Answers.castLE hT).injective _
  have h2 : (V.tgame (2 ^ n)).doubled.len p = (V.tgame (2 ^ n)).len p.2 := rfl
  unfold IsXBit IsZBit
  rw [e]
  by_cases hj : j < (V.tgame (2 ^ n)).doubled.len p
  · rw [SV.encObs_ansProj_bit p hle _ 0 ⟨j, hj⟩ fun v => by
      simp [ofVec, List.getD_eq_getElem?_getD, hj]]
    exact ⟨SV.signedPerm p _, fun h => ⟨SV.signedPerm p _, SV.zAligned p _ h⟩⟩
  · rw [SV.encObs_ansProj_const p hle _ 0 false fun v =>
      List.getD_eq_default _ _ (by simp [ofVec]; omega)]
    exact ⟨isSignedPerm_bitSign_smul_one _, fun _ =>
      ⟨isSignedPerm_bitSign_smul_one _, isDiag_bitSign_smul_one _⟩⟩

end Input

/-! ## The honest strategy, in one statement -/

open MIPRE.Introspection MIPRE.Introspection.DecisionCompiler MIPRE.Introspection.SourceCompiler
open MIPRE.Introspection.PauliSamplerParameters

/-- **ZPC completeness of the tailored question reduction, the strategy** (P3c): for an input
normal form verifier `W` presenting the tailored verifier `V`, with a perfect PCC strategy `RW`
at index `2^n` whose answers have `V`'s lengths and whose answer bits are signed permutations,
diagonal below `V`'s readable length, the honest strategy `raw` of the reference verifier's
typed game is a perfect PCC strategy that charges only well-formed answers satisfying the
readable conditions (`hsupp`), whose bit observables along the padded layout are signed
permutations (`hperm`), diagonal at the readable bits (`hdiag`). -/
theorem honest_zpc (c : ℕ) (hc : 2 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (W : Verifier 7) (lam n : ℕ) (hW : W.IsBounded lam) (hn : 1 ≤ n)
    (RW : SyncStrategy (W.game (2 ^ n) ((2 ^ n) ^ lam)).doubled) (hRW : RW.IsPCC)
    (hv : RW.value = 1) (V : TailoredVerifier 7)
    (hlen : ∀ p a, RW.P.M p a ≠ 0 →
      a.1.length = V.lenOf (2 ^ n) (toBits p.2) false + V.lenOf (2 ^ n) (toBits p.2) true)
    (hX : ∀ p j, IsXBit (RW.P.M p) fun a => a.1.getD j false)
    (hZ : ∀ p j, j < V.lenOf (2 ^ n) (toBits p.2) false →
      IsZBit (RW.P.M p) fun a => a.1.getD j false) :
    ∃ R : SyncStrategy (rawGame c (one_le_c hc) he U (W.sampler.prog, W.decider.prog)
        lam n).doubled,
      R.IsPCC ∧ R.value = 1 ∧
      (∀ q a, ¬Complete.okT V W c lam (dim_le W c hc hW hn) q.2 a → R.P.M q a = 0) ∧
      (∀ q (i : ℕ), IsSignedPerm (pvmObs (R.P.M q) fun a =>
        bitSign ((Complete.encT V W c lam (dim_le W c hc hW hn) q.2 a).getD i false))) ∧
      (∀ q (i : ℕ),
        i < Typed.lenR (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) q.2.1 →
        (pvmObs (R.P.M q) fun a =>
          bitSign ((Complete.encT V W c lam (dim_le W c hc hW hn) q.2 a).getD i false)).IsDiag) :=
  ⟨raw W RW hc he U hW hn, raw_isPCC W RW hc he U hW hn hRW,
    raw_value W RW hc he U hW hn hRW hv,
    fun q a h => by
      by_contra ha
      exact h (raw_support W RW he V hc hlen U hW hn q a ha),
    fun q i => raw_isXBit W RW he V hc hlen hX hZ U hW hn q i,
    fun q i hi => raw_isDiag W RW he V hc hlen hX hZ U hW hn q i hi⟩

/-- **The input's strategy on the game of `V.ofTNFVT U0`**, the same game as that of
`V.ofTNFV U0` (`ofTNFVT_game`). -/
noncomputable def inputSyncT (V : TailoredVerifier 7) (U0 : UniversalMachine) {n T : ℕ}
    (hT : (V.tgame (2 ^ n)).maxLen ≤ T) (SV : PermStrategy (V.tgame (2 ^ n)).doubled) :
    SyncStrategy ((V.ofTNFVT U0).game (2 ^ n) T).doubled :=
  (inputSync V U0 hT SV).copy _

theorem inputSyncT_isPCC (V : TailoredVerifier 7) (U0 : UniversalMachine) {n T : ℕ}
    (hT : (V.tgame (2 ^ n)).maxLen ≤ T) (SV : PermStrategy (V.tgame (2 ^ n)).doubled) :
    (inputSyncT V U0 hT SV).IsPCC :=
  SyncStrategy.isPCC_copy (inputSync_isPCC V U0 hT SV) _ fun x y => by
    rw [TailoredVerifier.ofTNFVT_game]; rfl

theorem inputSyncT_value (V : TailoredVerifier 7) (U0 : UniversalMachine) {n T : ℕ}
    (hT : (V.tgame (2 ^ n)).maxLen ≤ T) (SV : PermStrategy (V.tgame (2 ^ n)).doubled)
    (h : SV.value = 1) : (inputSyncT V U0 hT SV).value = 1 :=
  ((inputSync V U0 hT SV).value_copy _ (fun x y => by rw [TailoredVerifier.ofTNFVT_game]; rfl)
    (fun x y a b => by rw [TailoredVerifier.ofTNFVT_game]; rfl)).trans
    (inputSync_value V U0 hT SV h)

/-- **ZPC completeness of the tailored question reduction, the instance** (P3c): the input
`T.ofTNFVT U0` of a tailored verifier `T` with a perfect ZPC strategy at index `2^n` whose
answers fit the cutoff `(2^n)^lam`. The honest strategy of the reference verifier's typed game
meets the hypotheses `hsupp`, `hperm`, `hdiag` of `Complete.hasPerfectZPC_tpresented`. -/
theorem honest_zpc_ofTNFVT (c : ℕ) (hc : 2 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (T : TailoredVerifier 7) (U0 : UniversalMachine) (lam n : ℕ)
    (hW : (T.ofTNFVT U0).IsBounded lam) (hn : 1 ≤ n)
    (hT : (T.tgame (2 ^ n)).maxLen ≤ (2 ^ n) ^ lam) (hV : T.HasPerfectZPC (2 ^ n)) :
    ∃ R : SyncStrategy (rawGame c (one_le_c hc) he U
        ((T.ofTNFVT U0).sampler.prog, (T.ofTNFVT U0).decider.prog) lam n).doubled,
      R.IsPCC ∧ R.value = 1 ∧
      (∀ q a, ¬Complete.okT T (T.ofTNFVT U0) c lam (dim_le (T.ofTNFVT U0) c hc hW hn) q.2 a →
        R.P.M q a = 0) ∧
      (∀ q (i : ℕ), IsSignedPerm (pvmObs (R.P.M q) fun a =>
        bitSign ((Complete.encT T (T.ofTNFVT U0) c lam (dim_le (T.ofTNFVT U0) c hc hW hn) q.2
          a).getD i false))) ∧
      (∀ q (i : ℕ),
        i < Typed.lenR (fieldBits c lam n) (selectorBits c lam n) ((2 ^ n) ^ lam) q.2.1 →
        (pvmObs (R.P.M q) fun a =>
          bitSign ((Complete.encT T (T.ofTNFVT U0) c lam (dim_le (T.ofTNFVT U0) c hc hW hn) q.2
            a).getD i false)).IsDiag) := by
  obtain ⟨SV, hSV⟩ := hV
  exact honest_zpc c hc he U (T.ofTNFVT U0) lam n hW hn (inputSyncT T U0 hT SV)
    (inputSyncT_isPCC T U0 hT SV) (inputSyncT_value T U0 hT SV hSV) T
    (inputSync_len T U0 hT SV) (fun p j => (inputSync_bit T U0 hT SV p j).1)
    (fun p j => (inputSync_bit T U0 hT SV p j).2)

end MIPRE.Tailored.Intro.HonestChain

end
end

/- MIPRE.Background.Tailored.Intro.LpIntro -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The linear-constraints processor of the introspection verifier

Issue #281 (Phase 3 of `planning/aldous-lyons-track.md`): the linear-constraints processor
`P^intro` of the tailored presentation of `Introspection.seven`, at the input's three programs
`(S, L, P)` and the parameter `λ`. On `(n, x, y, a^R, b^R)`, for `λ ≥ 1` and `n ≥ 1`, its
program

1. prepares the shared resources as the decision kernel of `seven` does
   (`DecisionPreparation.prog`): the clock `2^{(λn + 1)^5}` in unary, the index `2^n`, the
   Pauli parameters `(k, j, 2^j)` in unary, `Q` and `R`;
2. puts `Q` and `R` in unary (`ClockArithmetic.bothUnary`);
3. runs the core `mainP` (`LpIntroCons.lean`) on the environment, with the input's description
   clamped to `λ` (`InputRuns.clamp`) stored in the program (`hardcode`).

At `λ = 0` it is the empty program, and at `n = 0` it inspects the index in place
(`LenIntro.lenWrap`) and outputs `nil`: both output the empty list of constraints.

* `lpIntroC c U V λ`, `lpIntroProgC c U`: the processor and its program from `(V, λ)`, in
  polynomial time (`lpIntroProgC_eq`);
* `lpIntroC_lpIs`: what it outputs, on every input, at positive `λ` and `n`;
  `lpIntroC_lpIs_zero`: the empty list at `λ = 0` or `n = 0`;
* `lpIntro`, `lpIntroProg`: the same at `sevenConstant` and `selfClockedUniversal`;
* `lpIntro_cons_eq`: **the `cons_eq` clause of `Output.IntroSpec`** for a `λ`-bounded input whose
  normal form verifier `T.ofTNFVT U0` is `λ`-bounded, at `n ≥ 1`;
  `introSpec_lenIntro_lpIntro`: the whole specification, with `LenIntro.lenIntro`.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.LpIntro

open Cost Cost.Data Cost.Prog Cost.PolyTimeFun CL MIPRE.Introspection InputRuns
open CL.Detyping CL.Detyping.Program

/-! ## The kernel input -/

/-- The prepared resources, the description typed. -/
abbrev KIn := Data × Metadata × Unary × ℕ × PauliSamplerParameters.Parameters × ℕ × ℕ

/-- The resources `DecisionPreparation.prog` prepares from `cons (encode M) x`. -/
def kernelInput (c : ℕ) (M : Metadata) (x : Data) : KIn :=
  let n := ClockSimulation.indexReader x
  (x, M, unary (ansBound 5 M.2 n), 2 ^ n, PauliSamplerParameters.parameters c M.2 n,
    SourceCompiler.registerBits c M.2 n, SourceCompiler.originalBound M.2 n)

theorem encode_kernelInput (c : ℕ) (M : Metadata) (x : Data) :
    encode (kernelInput c M x) =
      encode (DecisionPreparation.resources c (.cons (encode M) x)) := by
  rcases M with ⟨⟨S, L, P⟩, lam⟩
  simp [kernelInput, DecisionPreparation.resources, DecisionPreparation.inputRaw,
    DecisionPreparation.inputMetadata, DecisionPreparation.inputLambda, encode_prod,
    readNat_encode]

/-- The pair `(Q, R)` in the encoded resources. -/
def argQR : PolyTimeFun Data Data :=
  treeTail.comp (treeTail.comp (treeTail.comp (treeTail.comp treeTail)))

theorem argQR_kernelInput (c : ℕ) (M : Metadata) (x : Data) :
    argQR (encode (kernelInput c M x)) =
      encode (SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x),
        SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x)) := by
  simp [argQR, kernelInput, encode_prod]

/-- The readers of the raw input `(n, x, y, a, b)`. -/
def rX : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp treeTail)
def rY : PolyTimeFun Data BitStr := readBits.comp (treeHead.comp (treeTail.comp treeTail))
def rA : PolyTimeFun Data BitStr :=
  readBits.comp (treeHead.comp (treeTail.comp (treeTail.comp treeTail)))
def rB : PolyTimeFun Data BitStr :=
  readBits.comp (treeTail.comp (treeTail.comp (treeTail.comp treeTail)))

/-- The core's input, from the resources and `(Q, R)` in unary. -/
def toIIn : PolyTimeFun (KIn × (Unary × Unary)) IIn :=
  let k : PolyTimeFun (KIn × (Unary × Unary)) KIn := fst
  let raw : PolyTimeFun (KIn × (Unary × Unary)) Data := fst.comp k
  let env : PolyTimeFun (KIn × (Unary × Unary)) Env :=
    (fst.comp (snd.comp (snd.comp k))).pair ((fst.comp (snd.comp k)).pair
      ((fst.comp (snd.comp (snd.comp (snd.comp k)))).pair
        ((fst.comp (snd.comp (snd.comp (snd.comp (snd.comp k))))).pair snd)))
  (env.pair ((rA.comp raw).pair (rB.comp raw))).pair ((rX.comp raw).pair (rY.comp raw))

theorem toIIn_kernelInput (c lam n : ℕ) (M : Metadata) (hM : M.2 = lam) (xs ys aR bR : BitStr) :
    toIIn (kernelInput c M (encode (n, xs, ys, aR, bR)),
        (unary (SourceCompiler.registerBits c lam n), unary (SourceCompiler.originalBound lam n))) =
      ((envOf c lam n M, aR, bR), xs, ys) := by
  subst hM
  simp [toIIn, kernelInput, envOf, rX, rY, rA, rB, encode_prod, readBits_encode,
    ClockSimulation.indexReader, readNat_encode]

/-- The kernel: the core on the prepared input. -/
def kernel (U : ClockedUniversalMachine) : PolyTimeFun (KIn × (Unary × Unary)) (List BitStr) :=
  (mainP U).comp toIIn

/-- The core program on `cons (encode M) (n, x, y, a, b)`. -/
def core (c : ℕ) (U : ClockedUniversalMachine) : Prog :=
  DecisionPreparation.sequence (DecisionPreparation.prog c)
    (DecisionPreparation.sequence (DecisionPreparation.appendStage argQR ClockArithmetic.bothUnary)
      (kernel U).code)

theorem core_wellScoped (c : ℕ) (U : ClockedUniversalMachine) : (core c U).WellScoped 1 :=
  DecisionPreparation.sequence_closed (DecisionPreparation.prog_closed c)
    (DecisionPreparation.sequence_closed
      (DecisionPreparation.appendStage_closed _ ClockArithmetic.bothUnary_closed) (kernel U).closed)

theorem core_runs (c : ℕ) (U : ClockedUniversalMachine) (M : Metadata) (x : Data) :
    ∃ t, (core c U).Runs (.cons (encode M) x)
      (encode (kernel U (kernelInput c M x,
        (unary (SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x)),
          unary (SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x)))))) t := by
  obtain ⟨s₁, h₁⟩ := DecisionPreparation.prog_runs c (.cons (encode M) x)
  rw [← encode_kernelInput] at h₁
  obtain ⟨t₂, -, h₂⟩ := ClockArithmetic.bothUnary_runs
    (SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x))
    (SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x))
  rw [← argQR_kernelInput] at h₂
  obtain ⟨s₂, h₂'⟩ :=
    DecisionPreparation.appendStage_runs argQR ClockArithmetic.bothUnary_closed
    _ _ t₂ h₂
  obtain ⟨s₃, -, h₃⟩ := (kernel U).computes (kernelInput c M x,
    (unary (SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x)),
      unary (SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x))))
  have h₂'' : (DecisionPreparation.appendStage argQR ClockArithmetic.bothUnary).Runs
      (encode (kernelInput c M x)) (encode (kernelInput c M x,
        (unary (SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x)),
          unary (SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x))))) s₂ := by
    simpa only [encode_prod, encode_unary] using h₂'
  exact ⟨_, DecisionPreparation.sequence_runs (DecisionPreparation.sequence_closed
    (DecisionPreparation.appendStage_closed _ ClockArithmetic.bothUnary_closed)
      (kernel U).closed) h₁
    (DecisionPreparation.sequence_runs (kernel U).closed h₂'' h₃)⟩

/-! ## The processor -/

/-- The program of the processor at the input's programs `V` and `λ`: empty at `λ = 0`,
otherwise the core with the clamped description stored, behind the index test. -/
def lpProg (c : ℕ) (U : ClockedUniversalMachine) (V : Prog × Prog × Prog) (lam : ℕ) : Prog :=
  if lam = 0 then .nil else LenIntro.lenWrap (hardcode (core c U) (encode (clamp (V, lam))))

theorem lpProg_wellScoped (c : ℕ) (U : ClockedUniversalMachine) (V : Prog × Prog × Prog)
    (lam : ℕ) : (lpProg c U V lam).WellScoped 1 := by
  unfold lpProg
  split_ifs
  · trivial
  · exact LenIntro.lenWrap_wellScoped (hardcode_wellScoped (core_wellScoped c U) _)

/-- **The linear-constraints processor of the introspection verifier** at the constant `c`, the
clocked universal machine `U`, the input's programs `V` and the level `λ`. -/
def lpIntroC (c : ℕ) (U : ClockedUniversalMachine) (V : Prog × Prog × Prog) (lam : ℕ) :
    Decider :=
  ⟨lpProg c U V lam, lpProg_wellScoped c U V lam⟩

/-- **The processor's program from `(V, λ)`, in polynomial time.** -/
def lpIntroProgC (c : ℕ) (U : ClockedUniversalMachine) : PolyTimeFun Metadata Prog :=
  ite (AuxiliaryProgram.equal snd (const 0)) (const .nil)
    (LenIntro.lenWrapF.comp ((PolyTimeFun.smn Metadata).comp ((const (core c U)).pair clamp)))

theorem lpIntroProgC_eq (c : ℕ) (U : ClockedUniversalMachine) (V : Prog × Prog × Prog)
    (lam : ℕ) : lpIntroProgC c U (V, lam) = (lpIntroC c U V lam).prog := by
  simp only [lpIntroProgC, PolyTimeFun.ite_apply, AuxiliaryProgram.equal_iff, snd_apply,
    const_apply, comp_apply, pair_apply, PolyTimeFun.smn_apply, LenIntro.lenWrapF_apply]
  rfl

/-- **What the processor outputs** at positive `λ` and `n`: the core on the environment of the
clamped description. -/
theorem lpIntroC_lpIs (c : ℕ) (U : ClockedUniversalMachine) (V : Prog × Prog × Prog)
    {lam n : ℕ}
    (hl : 1 ≤ lam) (hn : 1 ≤ n) (xs ys aR bR : BitStr) :
    LpIs (lpIntroC c U V lam) n xs ys aR bR
      (mainP U ((envOf c lam n (clamp (V, lam)), aR, bR), xs, ys)) := by
  obtain ⟨t, ht⟩ := core_runs c U (clamp (V, lam)) (encode (n, xs, ys, aR, bR))
  have hidx : ClockSimulation.indexReader (encode (n, xs, ys, aR, bR)) = n := by
    simp [ClockSimulation.indexReader, encode_prod, readNat_encode]
  have hM : (clamp (V, lam)).2 = lam := rfl
  rw [hidx, hM, kernel, comp_apply, toIIn_kernelInput c lam n _ hM] at ht
  have ht' : (core c U).Runs (.cons (encode (clamp (V, lam))) (.cons (encode n)
      (encode (xs, ys, aR, bR)))) (encode (mainP U ((envOf c lam n (clamp (V, lam)), aR, bR),
        xs, ys))) t := by
    rw [show (Data.cons (encode n) (encode (xs, ys, aR, bR))) = encode (n, xs, ys, aR, bR) from
      (encode_prod _ _).symm]
    exact ht
  have hh := hardcode_time (core_wellScoped c U) ht'
  have hw := LenIntro.lenWrap_runs_pos (hardcode_wellScoped (core_wellScoped c U) _) hn _ _ _ hh
  have hrun : (lpIntroC c U V lam).prog.Runs (encode (n, xs, ys, aR, bR))
      (encode (mainP U ((envOf c lam n (clamp (V, lam)), aR, bR), xs, ys)))
      (t + (encode (clamp (V, lam))).size + (Data.cons (encode n) (encode (xs, ys, aR, bR))).size +
        3 + (Data.cons (encode n) (encode (xs, ys, aR, bR))).size + 4) := by
    show (lpProg c U V lam).Runs _ _ _
    rw [lpProg, if_neg (by omega),
      show (encode (n, xs, ys, aR, bR) : Data) = Data.cons (encode n) (encode (xs, ys, aR, bR))
        from encode_prod _ _]
    exact hw
  exact ⟨_, _, hrun, bitsListD_encode _⟩

/-- **At `λ = 0` or `n = 0` the processor outputs no constraint.** -/
theorem lpIntroC_lpIs_zero (c : ℕ) (U : ClockedUniversalMachine) (V : Prog × Prog × Prog)
    {lam n : ℕ} (h : lam = 0 ∨ n = 0) (xs ys aR bR : BitStr) :
    LpIs (lpIntroC c U V lam) n xs ys aR bR [] := by
  rcases h with rfl | rfl
  · refine ⟨1, .nil, ?_, rfl⟩
    show (lpProg c U V 0).Runs _ _ _
    rw [lpProg, if_pos rfl]
    exact Eval.nil _
  · by_cases hl : lam = 0
    · subst hl
      refine ⟨1, .nil, ?_, rfl⟩
      show (lpProg c U V 0).Runs _ _ _
      rw [lpProg, if_pos rfl]
      exact Eval.nil _
    · refine ⟨3, .nil, ?_, rfl⟩
      show (lpProg c U V lam).Runs _ _ _
      rw [lpProg, if_neg hl, encode_prod]
      exact LenIntro.lenWrap_runs_zero _ _

/-! ## At the constant of `Introspection.seven` -/

/-- **The linear-constraints processor `P^intro_λ`** of the tailored presentation of
`Introspection.seven`, at the input's programs `V`. -/
def lpIntro (V : Prog × Prog × Prog) (lam : ℕ) : Decider :=
  lpIntroC sevenConstant selfClockedUniversal V lam

/-- Its program from `(V, λ)`, in polynomial time. -/
def lpIntroProg : PolyTimeFun ((Prog × Prog × Prog) × ℕ) Prog :=
  lpIntroProgC sevenConstant selfClockedUniversal

theorem lpIntroProg_eq (V : Prog × Prog × Prog) (lam : ℕ) :
    lpIntroProg (V, lam) = (lpIntro V lam).prog :=
  lpIntroProgC_eq sevenConstant selfClockedUniversal V lam

/-- At `λ = 0` or `n = 0`, the processor outputs no constraint. -/
theorem lpIntro_lpIs_zero {V : Prog × Prog × Prog} {lam n : ℕ} (h : lam = 0 ∨ n = 0)
    (xs ys aR bR : BitStr) : LpIs (lpIntro V lam) n xs ys aR bR [] :=
  lpIntroC_lpIs_zero _ _ V h xs ys aR bR

/-! ## The specification -/

theorem toBits_qe {c : ℕ} {hc : 1 ≤ c} {he : Even c} {lam n : ℕ} {U : ClockedUniversalMachine}
    {V : Verifier 7} (hl : 1 ≤ lam) (hn : 1 ≤ n)
    (x : Coord Label (Fin (PauliSampler.dimension c lam n)) → ZMod 2) :
    CL.toBits (Output.qe c hc he U V hl hn x) =
      CL.toBits (DeciderProgram.vectorEquiv (PauliSampler.dimension c lam n) x) := by
  simp only [Output.qe, Equiv.trans_apply]
  exact Verifier.toBits_dimensionEquiv _ _

/-- **The `cons_eq` clause of the specification**, at a constant `c`: for a `λ`-bounded input
`T` and a `λ`-bounded normal form verifier `V` with `T`'s sampler program, at `n ≥ 1`, the
processor outputs at every pair of detyped questions the presented game's constraints. -/
theorem lpIntroC_cons_eq {c : ℕ} (hc : 1 ≤ c) (he : Even c) {lam n : ℕ}
    (U : ClockedUniversalMachine) (T : TailoredVerifier 7) (V : Verifier 7)
    (hT : T.IsBounded lam) (hV : V.IsBounded lam) (hl : 1 ≤ lam) (hn : 1 ≤ n)
    (hsamp : V.sampler.prog = T.sampler.prog)
    (hs : V.sampler.dim (2 ^ n) ≤ SourceCompiler.registerBits c lam n)
    (x y : Coord Label (Fin (PauliSampler.dimension c lam n)) → ZMod 2) (aR bR : BitStr) :
    LpIs (lpIntroC c U T.progs lam) n (CL.toBits (Output.qe c hc he U V hl hn x))
      (CL.toBits (Output.qe c hc he U V hl hn y)) aR bR
      ((presented DecisionCompiler.graph (Sound.H c hc he lam n U V)
        (Sound.tdata c hc he lam n T V hs
          (regKerGens (SourceCompiler.registerBits c lam n)))).cons x y aR bR) := by
  have h := lpIntroC_lpIs c U T.progs hl hn (CL.toBits (Output.qe c hc he U V hl hn x))
    (CL.toBits (Output.qe c hc he U V hl hn y)) aR bR
  rw [toBits_qe, toBits_qe] at h ⊢
  have hm := mainP_spec U hc he T V hT hV hn hsamp hs x y aR bR
  change LpIs _ n _ _ aR bR (mainP U ((envT c lam n T, aR, bR), _, _)) at h
  rw [hm] at h
  convert h using 1
  unfold presented TypedData.detype
  dsimp only
  cases hE : edgeOf DecisionCompiler.graph x y <;> (erw [hE]; try rfl)

/-- **The `cons_eq` clause of `Output.IntroSpec` for `lpIntro`**: for a `λ`-bounded tailored
input `T` whose normal form verifier `T.ofTNFVT U0` is `λ`-bounded, at `n ≥ 1`, with the kernel
generators `regKerGens`. -/
theorem lpIntro_cons_eq {lam n : ℕ} (T : TailoredVerifier 7) (U0 : UniversalMachine)
    (hT : T.IsBounded lam) (hV : (T.ofTNFVT U0).IsBounded lam) (hl : 1 ≤ lam) (hn : 1 ≤ n)
    (hs : (T.ofTNFVT U0).sampler.dim (2 ^ n) ≤ SourceCompiler.registerBits sevenConstant lam n)
    (x y : Coord Label (Fin (PauliSampler.dimension sevenConstant lam n)) → ZMod 2)
    (aR bR : BitStr) :
    LpIs (lpIntro T.progs lam) n
      (CL.toBits (Output.qe sevenConstant one_le_sevenConstant sevenConstant_spec.2.1
        selfClockedUniversal (T.ofTNFVT U0) hl hn x))
      (CL.toBits (Output.qe sevenConstant one_le_sevenConstant sevenConstant_spec.2.1
        selfClockedUniversal (T.ofTNFVT U0) hl hn y)) aR bR
      ((presented DecisionCompiler.graph (Sound.H sevenConstant one_le_sevenConstant
          sevenConstant_spec.2.1 lam n selfClockedUniversal (T.ofTNFVT U0))
        (Sound.tdata sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 lam n T
          (T.ofTNFVT U0) hs (regKerGens (SourceCompiler.registerBits sevenConstant lam n)))).cons
        x y aR bR) :=
  lpIntroC_cons_eq one_le_sevenConstant sevenConstant_spec.2.1 selfClockedUniversal T _ hT hV hl hn
    rfl hs x y aR bR

/-- **The specification `Output.IntroSpec` of the output's two programs**, with
`LenIntro.lenIntro` and `lpIntro`: for a `λ`-bounded tailored input `T` whose normal form verifier
`T.ofTNFVT U0` is `λ`-bounded, at `n ≥ 1`, with the kernel generators `regKerGens`. -/
theorem introSpec_lenIntro_lpIntro {lam n : ℕ} (T : TailoredVerifier 7) (U0 : UniversalMachine)
    (hT : T.IsBounded lam) (hV : (T.ofTNFVT U0).IsBounded lam) (hl : 1 ≤ lam) (hn : 1 ≤ n)
    (hs : (T.ofTNFVT U0).sampler.dim (2 ^ n) ≤ SourceCompiler.registerBits sevenConstant lam n) :
    Output.IntroSpec sevenConstant one_le_sevenConstant sevenConstant_spec.2.1
      selfClockedUniversal (T.ofTNFVT U0) hl hn
      (presented DecisionCompiler.graph (Sound.H sevenConstant one_le_sevenConstant
          sevenConstant_spec.2.1 lam n selfClockedUniversal (T.ofTNFVT U0))
        (Sound.tdata sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 lam n T
          (T.ofTNFVT U0) hs (regKerGens (SourceCompiler.registerBits sevenConstant lam n))))
      (LenIntro.lenIntro lam) (lpIntro T.progs lam) where
  lenR_eq x := by
    rw [toBits_qe]
    exact (LenIntro.lenIntroC_lenIs_detype sevenConstant hl hn _ rfl rfl _ _ _ x).1
  lenL_eq x := by
    rw [toBits_qe]
    exact (LenIntro.lenIntroC_lenIs_detype sevenConstant hl hn _ rfl rfl _ _ _ x).2
  cons_eq x y aR bR := lpIntro_cons_eq T U0 hT hV hl hn hs x y aR bR

end MIPRE.Tailored.Intro.LpIntro

end
end

/- MIPRE.Background.Tailored.Intro.LpIntroCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# The costs of the introspection processor

Issue #281. The linear-constraints processor `lpIntroC c U V λ` of `LpIntro.lean`:

* `lpIntroC_size`, `lpIntroC_size_le`: its description has size at most `C (λ + 1)^C`, whatever
  the input programs `V` (the clamped description has size at most `19 (λ + 1)`);
* `core_runs_poly`: the core runs within a fixed polynomial of any bound `v` of the input, the
  clock `2^{(λn + 1)^5}` and `Q`, `R` (the decision kernel's `prog_runs_poly`, the unary
  conversion, and the core's `PolyTimeFun` on the prepared input);
* `lpIntroC_budget`: one constant `C` with the processor within `2^{(λn + 1)^C}` at degree `C`
  on every input, malformed included, and for every `V` — the shape of `Introspection.budget`.
-/

noncomputable section

namespace MIPRE.Tailored.Intro.LpIntro

open Cost Cost.Data Cost.Prog Cost.PolyTimeFun CL MIPRE.Introspection InputRuns Polynomial
open CL.Detyping CL.Detyping.Program

/-! ## The size of the description -/

theorem esize_lenWrap (p : Prog) : esize (LenIntro.lenWrap p) = esize p + 54 := by
  simp only [LenIntro.lenWrap, callVar, Prog.esize_eq_size_toData, Prog.toData, Data.size_cons,
    Data.size_nil, Data.size_ofNat]
  omega

/-- The size of the processor's description. -/
theorem lpIntroC_size (c : ℕ) (U : ClockedUniversalMachine) (V : Prog × Prog × Prog)
    (lam : ℕ) :
    (lpIntroC c U V lam).size ≤ esize (core c U) + 19 * (lam + 1) + 89 := by
  change esize (lpProg c U V lam) ≤ _
  unfold lpProg
  split_ifs
  · simp only [Prog.esize_eq_size_toData, Prog.toData, Data.size_cons, Data.size_nil,
      Data.size_ofNat]
    omega
  · rw [esize_lenWrap, hardcode_size]
    have := clamp_size V lam
    change esize (core c U) + esize (clamp (V, lam)) + 35 + 54 ≤ _
    omega

/-- **The processor's description has size at most `C (λ + 1)^C`**, for every input. -/
theorem lpIntroC_size_le (c : ℕ) (U : ClockedUniversalMachine) : ∃ C : ℕ,
    ∀ (V : Prog × Prog × Prog) (lam : ℕ),
      (lpIntroC c U V lam).size ≤ C * (lam + 1) ^ C := by
  refine ⟨esize (core c U) + 110, fun V lam => (lpIntroC_size c U V lam).trans ?_⟩
  have h1 : lam + 1 ≤ (lam + 1) ^ (esize (core c U) + 110) :=
    Nat.le_self_pow (by omega) _
  nlinarith

/-! ## The run of the core -/

/-- A polynomial for the conversion of `(Q, R)` to unary. -/
def bothPoly : Polynomial ℕ :=
  2 * ((X + 2) * ((X + 1) * (4 * X + 14) + 7 * (4 * X + 1) + 8 * X + 90)) + 12 * X + 22

theorem bothPoly_eval (v : ℕ) :
    bothPoly.eval v = 2 * PauliSamplerParameters.unaryMajorant v + 12 * v + 22 := by
  simp only [bothPoly, PauliSamplerParameters.unaryMajorant, eval_add, eval_mul, eval_X,
    eval_ofNat, eval_one]

theorem esize_le_of_le {x v : ℕ} (h : x ≤ v) : esize x ≤ 4 * v + 1 :=
  (esize_nat_le x).trans (by have := (Nat.size_le.mpr Nat.lt_two_pow_self : x.size ≤ x); omega)

theorem bothCost_le {Q R v : ℕ} (hQ : Q ≤ v) (hR : R ≤ v) :
    ClockArithmetic.unaryCost Q + ClockArithmetic.unaryCost R + esize Q + esize R + 2 * Q +
      2 * R + 20 ≤ bothPoly.eval v := by
  have h1 := PauliSamplerParameters.unaryCost_le hQ
  have h2 := PauliSamplerParameters.unaryCost_le hR
  have e1 := esize_le_of_le hQ
  have e2 := esize_le_of_le hR
  rw [bothPoly_eval]
  omega

/-- The polynomial of the core. -/
def corePoly (c : ℕ) (U : ClockedUniversalMachine) : Polynomial ℕ :=
  DecisionPreparation.preparationPoly c +
    DecisionPreparation.appendPoly argQR (DecisionPreparation.preparationPoly c) bothPoly +
    (kernel U).timeBound.comp
      (DecisionPreparation.appendPoly argQR (DecisionPreparation.preparationPoly c) bothPoly) + 2

/-- **The core runs within a fixed polynomial** of any bound `v` of the input, the clock, `Q` and
`R`, at positive `λ` and index. -/
theorem core_runs_poly {c v : ℕ} (hc : 1 ≤ c) (U : ClockedUniversalMachine) (M : Metadata)
    (x : Data) (hl : 1 ≤ M.2) (hn : 1 ≤ ClockSimulation.indexReader x)
    (hz : esize M + x.size + 1 ≤ v) (hB : ansBound 5 M.2 (ClockSimulation.indexReader x) ≤ v)
    (hQ : SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x) ≤ v)
    (hR : SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x) ≤ v) :
    ∃ t ≤ (corePoly c U).eval v, (core c U).Runs (.cons (encode M) x)
      (encode (kernel U (kernelInput c M x,
        (unary (SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x)),
          unary (SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x)))))) t := by
  have hmeta : DecisionPreparation.inputLambda (.cons (encode M) x) = M.2 := by
    rcases M with ⟨⟨S, L, P⟩, lam⟩
    simp [DecisionPreparation.inputLambda, DecisionPreparation.inputMetadata, encode_prod,
      readNat_encode]
  obtain ⟨s₁, hs₁, h₁⟩ := DecisionPreparation.prog_runs_poly hc (.cons (encode M) x)
    (by rw [hmeta]; exact hl) hn (by change (encode M).size + x.size + 1 ≤ v; exact hz)
    (by rw [hmeta]; exact hB)
  rw [← encode_kernelInput] at h₁
  obtain ⟨t₂, ht₂, h₂⟩ := ClockArithmetic.bothUnary_runs
    (SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x))
    (SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x))
  rw [← argQR_kernelInput] at h₂
  obtain ⟨s₂, hs₂, h₂'⟩ := DecisionPreparation.appendStage_runs_poly argQR
    ClockArithmetic.bothUnary_closed (DecisionPreparation.preparationPoly c) bothPoly v _ _
    (h₁.size_le.trans hs₁) t₂ (ht₂.trans (bothCost_le hQ hR)) h₂
  have h₂'' : (DecisionPreparation.appendStage argQR ClockArithmetic.bothUnary).Runs
      (encode (kernelInput c M x)) (encode (kernelInput c M x,
        (unary (SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x)),
          unary (SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x))))) s₂ := by
    simpa only [encode_prod, encode_unary] using h₂'
  obtain ⟨s₃, hs₃, h₃⟩ := (kernel U).computes (kernelInput c M x,
    (unary (SourceCompiler.registerBits c M.2 (ClockSimulation.indexReader x)),
      unary (SourceCompiler.originalBound M.2 (ClockSimulation.indexReader x))))
  have hsz := h₂''.size_le.trans hs₂
  have he := polynomial_eval_mono (kernel U).timeBound hsz
  refine ⟨_, ?_, DecisionPreparation.sequence_runs (DecisionPreparation.sequence_closed
    (DecisionPreparation.appendStage_closed _ ClockArithmetic.bothUnary_closed)
      (kernel U).closed) h₁
    (DecisionPreparation.sequence_runs (kernel U).closed h₂'' h₃)⟩
  simp only [corePoly, eval_add, eval_comp, eval_ofNat]
  change s₃ ≤ (kernel U).timeBound.eval (encode _ : Data).size at hs₃
  omega

/-! ## The budget -/

/-- The run of the processor at positive `λ` and `n`, on every input, with its cost. -/
theorem lpIntroC_runs_poly {c v : ℕ} (hc : 1 ≤ c) (U : ClockedUniversalMachine)
    (V : Prog × Prog × Prog) {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (d : Data)
    (hz : 19 * (lam + 1) + 4 * n + d.size + 3 ≤ v) (hB : ansBound 5 lam n ≤ v)
    (hQ : SourceCompiler.registerBits c lam n ≤ v)
    (hR : SourceCompiler.originalBound lam n ≤ v) :
    ∃ r, ∃ t ≤ (corePoly c U).eval v + 2 * v + 7,
      (lpIntroC c U V lam).prog.Runs (.cons (encode n) d) r t := by
  have hidx : ClockSimulation.indexReader (.cons (encode n) d) = n := by
    simp [ClockSimulation.indexReader, readNat_encode]
  have hM : (clamp (V, lam)).2 = lam := rfl
  have hsM := clamp_size V lam
  have hsn := esize_le_of_le (le_refl n)
  have hxs : (Data.cons (encode n) d).size = esize n + d.size + 1 := rfl
  obtain ⟨t, ht, hr⟩ := core_runs_poly (v := v) hc U (clamp (V, lam)) (.cons (encode n) d)
    (by rw [hM]; exact hl) (by rw [hidx]; exact hn) (by omega) (by rw [hM, hidx]; exact hB)
    (by rw [hM, hidx]; exact hQ) (by rw [hM, hidx]; exact hR)
  have hh := hardcode_time (core_wellScoped c U) hr
  have hw := LenIntro.lenWrap_runs_pos (hardcode_wellScoped (core_wellScoped c U) _) hn _ _ _ hh
  refine ⟨_, _, ?_, (show (lpProg c U V lam).Runs _ _ _ by
    rw [lpProg, if_neg (by omega)]; exact hw)⟩
  change t + esize (clamp (V, lam)) + (Data.cons (encode n) d).size + 3 +
    (Data.cons (encode n) d).size + 4 ≤ _
  omega

theorem small_le_two_pow {u E : ℕ} (hu : 1 ≤ u) (hE : 3 ≤ E) :
    64 * (u + 1) ≤ 2 ^ ((u + 1) ^ E) := by
  have h1 : u + 1 ≤ 2 ^ u := Nat.lt_two_pow_self
  have h2 : (u + 1) ^ 3 ≤ (u + 1) ^ E := Nat.pow_le_pow_right (by omega) hE
  have h3 : u + 6 ≤ (u + 1) ^ 3 := by
    have h4 : 4 ≤ (u + 1) ^ 2 := by nlinarith
    calc u + 6 ≤ 4 * (u + 1) := by omega
      _ ≤ (u + 1) ^ 2 * (u + 1) := Nat.mul_le_mul_right _ h4
      _ = (u + 1) ^ 3 := by ring
  calc 64 * (u + 1) ≤ 2 ^ 6 * 2 ^ u := by omega
    _ = 2 ^ (u + 6) := by rw [← pow_add]; ring_nf
    _ ≤ 2 ^ ((u + 1) ^ E) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- **The costs of the processor**, in the shape of `Introspection.budget`: one constant `C` with
the processor within `2^{(λn + 1)^C}` at degree `C` on every input, for every input description. -/
theorem lpIntroC_budget {c : ℕ} (hc : 1 ≤ c) (U : ClockedUniversalMachine) : ∃ C : ℕ,
    ∀ (V : Prog × Prog × Prog) (lam n : ℕ),
      (lpIntroC c U V lam).TimeBoundAt n (ansBound C lam n) C := by
  have hF : PolyBounded fun v => (corePoly c U).eval v + 2 * v + 7 :=
    ((PolyBounded.eval _ PolyBounded.id).add (PolyBounded.id.const_mul 2)).add_const 7
  obtain ⟨L, hL⟩ := hF.exists_le_pow
  set E := 4 * c + 9 with hE
  refine ⟨E + 3 * L + 1, fun V lam n d => ?_⟩
  have hs := Data.size_pos d
  have hpos : 1 ≤ (d.size + 1) ^ (E + 3 * L + 1) := Nat.one_le_pow _ _ (by omega)
  have hab : 1 ≤ ansBound (E + 3 * L + 1) lam n := Nat.one_le_two_pow
  by_cases hl : lam = 0
  · subst hl
    refine ⟨.nil, 1, Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)), ?_⟩
    show (lpProg c U V 0).Runs _ _ _
    rw [lpProg, if_pos rfl]
    exact Eval.nil _
  by_cases hn : n = 0
  · subst hn
    refine ⟨.nil, 3, ?_, ?_⟩
    · have h2 : 2 ≤ (d.size + 1) ^ (E + 3 * L + 1) :=
        (show 2 ≤ d.size + 1 by omega).trans (Nat.le_self_pow (by omega) _)
      simp only [ansBound, Nat.mul_zero, Nat.zero_add, one_pow, pow_one]
      omega
    · show (lpProg c U V lam).Runs _ _ _
      rw [lpProg, if_neg hl]
      exact LenIntro.lenWrap_runs_zero _ _
  have hl1 : 1 ≤ lam := by omega
  have hn1 : 1 ≤ n := by omega
  obtain ⟨hlz, hnz, -, hQz, hRz⟩ := LenIntro.params_le_scale c hl1 hn1
  set u := lam * n with hu
  have hu1 : 1 ≤ u := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  set B := 2 ^ ((u + 1) ^ E) with hB
  -- the three parts of the bound
  have hA1 : ansBound 5 lam n ≤ B := by
    unfold ansBound
    exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (by omega))
  have hA2 : LenIntro.scale c u ≤ B := by
    unfold LenIntro.scale
    apply Nat.pow_le_pow_right (by norm_num)
    have h1 : (2 * c + 2) * (u + 2) ≤ (4 * c + 4) * (u + 1) := by nlinarith
    exact h1.trans (LenIntro.mul_le_pow hu1 (by omega)
      ((show 4 * c + 4 ≤ E - 1 by omega).trans Nat.lt_two_pow_self.le))
  have hA3 : 19 * (lam + 1) + 4 * n + 3 ≤ B := by
    have hlu : lam ≤ u := Nat.le_mul_of_pos_right lam hn1
    have hnu : n ≤ u := Nat.le_mul_of_pos_left n hl1
    exact le_trans (by omega) (small_le_two_pow hu1 (by omega : 3 ≤ E))
  set v := ansBound 5 lam n + LenIntro.scale c u + (19 * (lam + 1) + 4 * n + 3) + d.size with hv
  obtain ⟨r, t, ht, hr⟩ := lpIntroC_runs_poly (v := v) hc U V hl1 hn1 d (by omega) (by omega)
    (by omega) (by omega)
  refine ⟨r, t, ?_, hr⟩
  have hB1 : 1 ≤ B := Nat.one_le_two_pow
  have hv2 : 2 ≤ v := by
    have := ClockArithmetic.clock_arguments_le (by decide : 1 ≤ 5) hl1 hn1
    omega
  have hvle : v ≤ (3 * B) * (d.size + 1) := by nlinarith
  have hvL : v ^ L ≤ (3 * B) ^ L * (d.size + 1) ^ L := by
    rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hvle L
  -- `(3B)^L ≤ 2^{(u + 1)^C}`
  have hexp : L * ((u + 1) ^ E + 2) ≤ (u + 1) ^ (E + 3 * L + 1) := by
    have hx : 1 ≤ (u + 1) ^ E := Nat.one_le_pow _ _ (by omega)
    have h1 : L * ((u + 1) ^ E + 2) ≤ 3 * L * (u + 1) ^ E := by nlinarith
    have h2 : 3 * L ≤ (u + 1) ^ (3 * L + 1) :=
      (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    calc L * ((u + 1) ^ E + 2) ≤ 3 * L * (u + 1) ^ E := h1
      _ ≤ (u + 1) ^ (3 * L + 1) * (u + 1) ^ E := Nat.mul_le_mul_right _ h2
      _ = (u + 1) ^ (E + 3 * L + 1) := by rw [← pow_add]; ring_nf
  have h3B : (3 * B) ^ L ≤ ansBound (E + 3 * L + 1) lam n := by
    have : 3 * B ≤ 2 ^ ((u + 1) ^ E + 2) := by rw [pow_add]; omega
    calc (3 * B) ^ L ≤ (2 ^ ((u + 1) ^ E + 2)) ^ L := Nat.pow_le_pow_left this L
      _ = 2 ^ (L * ((u + 1) ^ E + 2)) := by rw [← pow_mul, Nat.mul_comm]
      _ ≤ ansBound (E + 3 * L + 1) lam n := Nat.pow_le_pow_right (by norm_num) hexp
  have hdeg : (d.size + 1) ^ L ≤ (d.size + 1) ^ (E + 3 * L + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc t ≤ (corePoly c U).eval v + 2 * v + 7 := ht
    _ ≤ v ^ L := hL v hv2
    _ ≤ (3 * B) ^ L * (d.size + 1) ^ L := hvL
    _ ≤ ansBound (E + 3 * L + 1) lam n * (d.size + 1) ^ (E + 3 * L + 1) := Nat.mul_le_mul h3B hdeg

/-! ## At the constant of `Introspection.seven` -/

/-- **The costs of `lpIntro`**, in the shape of `Introspection.budget`. -/
theorem lpIntro_budget : ∃ C : ℕ, ∀ (V : Prog × Prog × Prog) (lam n : ℕ),
    (lpIntro V lam).TimeBoundAt n (Introspection.budget C lam n).D
      (Introspection.budget C lam n).k :=
  lpIntroC_budget one_le_sevenConstant selfClockedUniversal

/-- **`|LP^intro| ≤ C (λ + 1)^C`**, for every input. -/
theorem lpIntro_size_le : ∃ C : ℕ, ∀ (V : Prog × Prog × Prog) (lam : ℕ),
    (lpIntro V lam).size ≤ C * (lam + 1) ^ C :=
  lpIntroC_size_le sevenConstant selfClockedUniversal

end MIPRE.Tailored.Intro.LpIntro

end
end

/- MIPRE.Background.Tailored.Intro.CompleteContract -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Completeness of the output tailored verifier, in the contract's form

Phase 3c of `planning/aldous-lyons-track.md` (issue #281), the counterpart of
`Output.soundness_contract`. For a `λ`-bounded tailored verifier `T` with a perfect ZPC strategy
at index `2^n`, whose normal form verifier `T.ofTNFVT U0` is `Cλ`-bounded (`C ≥ 2`), the output
tailored verifier at `Cλ` has a perfect ZPC strategy at index `n` as soon as its programs meet
the specification `IntroSpec`.

The strategy is the honest strategy of the reference verifier's typed game
(`HonestChain.honest_zpc_ofTNFVT`), which meets the three conditions of
`Complete.hasPerfectZPC_tpresented`; `Output.hasPerfectZPC_outTV` carries it to the output. The
input's answers fit the cutoff `(2^n)^(Cλ)` by the length bound of a `λ`-bounded verifier
(`Output.maxLen_le_of_isBounded`).
-/

namespace MIPRE.Tailored.Intro.Output

open Cost CL MIPRE.SAT MIPRE.Introspection MIPRE.QLD SourceCompiler PauliSamplerParameters
open DecisionCompiler CL.Detyping.DeciderProgram

/-- **Completeness of the output, in the contract's form**: for a `λ`-bounded input `T` with a
perfect ZPC strategy at index `2^n`, whose normal form verifier is `Cλ`-bounded (`C ≥ 2`), when
the output's programs meet the specification at `Cλ`, the output's `n`-th game has a perfect
ZPC strategy. -/
theorem completeness_contract (T : TailoredVerifier 7) (U0 : UniversalMachine) {C lam n : ℕ}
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
    (hZ : T.HasPerfectZPC (2 ^ n)) :
    (outTV sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 (C * lam)
      L P).HasPerfectZPC n := by
  have hm : 2 ≤ 2 ^ n := (two_le_exp_index_iff n).mpr hn
  have hlen : (T.tgame (2 ^ n)).maxLen ≤ (2 ^ n) ^ (C * lam) :=
    (maxLen_le_of_isBounded hT hm).trans (Nat.pow_le_pow_right (by omega) (by nlinarith))
  obtain ⟨R, hR, hval, hsupp, hperm, hdiag⟩ :=
    HonestChain.honest_zpc_ofTNFVT sevenConstant sevenConstant_spec.1 sevenConstant_spec.2.1
      selfClockedUniversal T U0 (C * lam) n hV hn hlen hZ
  exact hasPerfectZPC_outTV T sevenConstant_spec.1 hkg (acceptsAsInput_ofTNFVT T U0 n) hV h
    R hR hval hsupp hperm hdiag

end MIPRE.Tailored.Intro.Output

end

/- MIPRE.Background.Tailored.Intro.Inhabit -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# Question reduction for tailored verifiers

`TailoredIntrospection 7` inhabited (blueprint `thm:tailored-qr`, paper II's
`thm:h_level_question_reduciton`, II:5712, in value form), on Route A of
`planning/aldous-lyons-track.md`: the tailored presentation of `Introspection.seven`.

The input's normal form verifier is `C₀ λ`-bounded for a `λ`-bounded input
(`TailoredVerifier.ofTNFVT_isBounded`), so the output at `λ` is the output tailored verifier
`Output.outTV` at `M λ`, with `M = 2^{C₀+1} ≥ max(C₀, 2)` a power of two so that `λ ↦ M λ` is a
polynomial-time function (`Scale.mulPow2F`): `seven`'s sampler, the answer-length calculator
`LenIntro.lenIntro` and the linear-constraints processor `LpIntro.lpIntro`, both at `M λ`. The
two programs meet the specification `Output.IntroSpec` (`LpIntro.introSpec_lenIntro_lpIntro`),
so soundness is `Output.soundness_contract` and completeness at `n ≥ 1` is
`Output.completeness_contract`; at `n = 0` both programs output nothing and the trivial strategy
is perfect (`Scale.hasPerfectZPC_of_zero`). The budgets at `M λ` are budgets at `λ` with the
exponent multiplied by `M` (`Budget.sampler_within`, `Scale.ansBound_scale`).
-/

namespace MIPRE.Tailored.TailoredVerifier

/-- `λ`-boundedness of a tailored verifier is monotone in `λ`. -/
theorem IsBounded.mono {ℓ : ℕ} {T : TailoredVerifier ℓ}
    {lam lam' : ℕ} (h : T.IsBounded lam) (hle : lam ≤ lam') : T.IsBounded lam' := by
  obtain ⟨hmain, hsize⟩ := h
  refine ⟨fun n hn => ?_, hsize.trans hle⟩
  obtain ⟨hdim, hS, hL, hP, hB⟩ := hmain n hn
  have hpow : n ^ lam ≤ n ^ lam' := Nat.pow_le_pow_right (by omega) hle
  exact ⟨hdim.trans hpow, hS.mono hpow hle, hL.mono hpow hle, hP.mono hpow hle,
    Intro.Scale.LenBound.mono hB hpow⟩

end MIPRE.Tailored.TailoredVerifier

namespace MIPRE.Tailored.Intro.Inhabit

open Cost MIPRE.Introspection

/-! ## The constants -/

/-- The constant of `ofTNFVT_isBounded` for `selfUniversal`. -/
noncomputable def C₀ : ℕ := (TailoredVerifier.ofTNFVT_isBounded selfUniversal).choose

theorem C₀_spec {ℓ : ℕ} (V : TailoredVerifier ℓ) (lam : ℕ) (h : V.IsBounded lam) :
    (V.ofTNFVT selfUniversal).IsBounded (C₀ * lam) :=
  (TailoredVerifier.ofTNFVT_isBounded selfUniversal).choose_spec V lam h

/-- The exponent of the scale. -/
noncomputable def kM : ℕ := C₀ + 1

/-- The scale `M = 2^{C₀+1}`. -/
noncomputable def M : ℕ := 2 ^ kM

theorem C₀_le_M : C₀ ≤ M := (Nat.lt_two_pow_self).le.trans' (by simp [kM])

theorem two_le_M : 2 ≤ M := by
  unfold M kM
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ (C₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

theorem one_le_M : 1 ≤ M := by have := two_le_M; omega

/-- The calculator's constant. -/
noncomputable def C₁ : ℕ := Scale.lenIntro_within.choose

/-- The processor's time constant. -/
noncomputable def C₂ : ℕ := LpIntro.lpIntro_budget.choose

/-- The processor's size constant. -/
noncomputable def C₃ : ℕ := LpIntro.lpIntro_size_le.choose

/-- The complexity constant of the stage. -/
noncomputable def Cf : ℕ := M * sevenC + M * C₁ + M * C₂ + C₃ * M ^ C₃ + 1

/-! ## The stage -/

/-- The output at `λ`: the output tailored verifier at `M λ`. -/
noncomputable def output (V : Prog × Prog × Prog) (lam : ℕ) : TailoredVerifier 5 :=
  Output.outTV sevenConstant one_le_sevenConstant sevenConstant_spec.2.1 (M * lam)
    (LenIntro.lenIntro (M * lam)) (LpIntro.lpIntro V (M * lam))

theorem pow_le_pow_Cf (u k : ℕ) (hk : k ≤ Cf) : (u + 1) ^ k ≤ (u + 1) ^ Cf :=
  Nat.pow_le_pow_right (by omega) hk

theorem within (V : Prog × Prog × Prog) (lam n : ℕ) :
    (output V lam).Within n (Introspection.budget Cf lam n) := by
  have hM := one_le_M
  obtain ⟨hS, hd⟩ := Budget.sampler_within (Prog.nil, Prog.nil) hM lam n
  obtain ⟨hL, hLB⟩ := Scale.lenIntro_within.choose_spec M hM lam n
  have hP := LpIntro.lpIntro_budget.choose_spec V (M * lam) n
  have h1 : M * sevenC ≤ Cf := by unfold Cf; omega
  have h2 : M * C₁ ≤ Cf := by unfold Cf; omega
  have h3 : M * C₂ ≤ Cf := by unfold Cf; omega
  have h3' : C₂ ≤ Cf := (Nat.le_mul_of_pos_left _ hM).trans h3
  have hB1 : ansBound (M * C₁) lam n ≤ ansBound Cf lam n := InputRuns.ansBound_mono n h2 le_rfl
  have hB2 : ansBound C₂ (M * lam) n ≤ ansBound Cf lam n :=
    (Scale.ansBound_scale M C₂ lam n).trans (InputRuns.ansBound_mono n h3 le_rfl)
  refine ⟨hS.mono (pow_le_pow_Cf _ _ h1) h1, hd.trans (pow_le_pow_Cf _ _ h1),
    hL.mono hB1 h2, hP.mono hB2 h3', Scale.LenBound.mono hLB hB1⟩

theorem lp_size (V : Prog × Prog × Prog) (lam : ℕ) :
    (output V lam).lp.size ≤ Cf * (lam + 1) ^ Cf := by
  have h := LpIntro.lpIntro_size_le.choose_spec V (M * lam)
  change (LpIntro.lpIntro V (M * lam)).size ≤ _
  have hM := one_le_M
  have hC3 : C₃ ≤ Cf := by
    have : C₃ ≤ C₃ * M ^ C₃ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    unfold Cf; omega
  calc (LpIntro.lpIntro V (M * lam)).size ≤ C₃ * (M * lam + 1) ^ C₃ := h
    _ ≤ C₃ * (M ^ C₃ * (lam + 1) ^ C₃) := by
        apply Nat.mul_le_mul_left
        rw [← Nat.mul_pow]
        exact Nat.pow_le_pow_left (by nlinarith) _
    _ = (C₃ * M ^ C₃) * (lam + 1) ^ C₃ := by ring
    _ ≤ Cf * (lam + 1) ^ Cf :=
        Nat.mul_le_mul (by unfold Cf; omega) (pow_le_pow_Cf _ _ hC3)

theorem completeness (T : TailoredVerifier 7) (lam n : ℕ) (hT : T.IsBounded lam)
    (hZ : T.HasPerfectZPC (2 ^ n)) : (output T.progs lam).HasPerfectZPC n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Scale.hasPerfectZPC_of_zero _ 0
      (fun x κ => LenIntro.lenIntro_lenIs_zero (Or.inr rfl) x κ)
      (fun x y aR bR => LpIntro.lpIntro_lpIs_zero (Or.inr rfl) x y aR bR)
  have hl : 1 ≤ lam := by have := hT.two_le; omega
  have hM := two_le_M
  have hl' : 1 ≤ M * lam := Nat.mul_pos (by omega) hl
  have hV : (T.ofTNFVT selfUniversal).IsBounded (M * lam) :=
    (C₀_spec T lam hT).mono (Nat.mul_le_mul_right _ C₀_le_M)
  have hT' : T.IsBounded (M * lam) := hT.mono (Nat.le_mul_of_pos_left _ (by omega))
  have hs := VerifierSource.dimension_le_registerBits sevenConstant_spec.1 _ hV hn
  exact Output.completeness_contract T selfUniversal hM hl hn hT hV
    (kerGens_regKerGens _) (LpIntro.introSpec_lenIntro_lpIntro T selfUniversal hT' hV hl' hn hs) hZ

theorem soundness (T : TailoredVerifier 7) (lam n : ℕ) (ε : ℝ) (hT : T.IsBounded lam)
    (hn : 1 ≤ n) (hε : 0 < ε) (hv : 1 - ε < (output T.progs lam).valStar n) :
    1 - Introspection.delta (CompiledSoundness.coefficient sevenConstant *
        (M : ℝ) ^ CompiledSoundness.coefficient sevenConstant) CompiledSoundness.exponent lam n ε ≤
      T.valStar (2 ^ n) := by
  have hl : 1 ≤ lam := by have := hT.two_le; omega
  have hM := two_le_M
  have hl' : 1 ≤ M * lam := Nat.mul_pos (by omega) hl
  have hV : (T.ofTNFVT selfUniversal).IsBounded (M * lam) :=
    (C₀_spec T lam hT).mono (Nat.mul_le_mul_right _ C₀_le_M)
  have hT' : T.IsBounded (M * lam) := hT.mono (Nat.le_mul_of_pos_left _ (by omega))
  have hs := VerifierSource.dimension_le_registerBits sevenConstant_spec.1 _ hV hn
  exact Output.soundness_contract T selfUniversal hM hl hn hT hV (kerGens_regKerGens _)
    (LpIntro.introSpec_lenIntro_lpIntro T selfUniversal hT' hV hl' hn hs) hε hv

/-- **Question reduction for tailored verifiers** (blueprint `thm:tailored-qr`, II:5712), at
input level `7`: the tailored presentation of `Introspection.seven` at `M λ`. -/
noncomputable def tailoredIntrospection : TailoredIntrospection 7 where
  a := CompiledSoundness.coefficient sevenConstant *
    (M : ℝ) ^ CompiledSoundness.coefficient sevenConstant
  b := CompiledSoundness.exponent
  one_le_a := by
    have h1 := CompiledSoundness.coefficient_one_le sevenConstant
    have hM : (1 : ℝ) ≤ M := by exact_mod_cast one_le_M
    have h2 : (1 : ℝ) ≤ (M : ℝ) ^ CompiledSoundness.coefficient sevenConstant :=
      Real.one_le_rpow hM (by linarith)
    nlinarith
  b_pos := CompiledSoundness.exponent_pos
  b_le_one := CompiledSoundness.exponent_le_one
  C := Cf
  sampler lam := PauliSampler.finalSampler sevenConstant one_le_sevenConstant
    sevenConstant_spec.2.1 7 (M * lam)
  samplerProg := (PauliSampler.finalCompiler sevenConstant 7).comp (Scale.mulPow2F kM)
  samplerProg_eq lam := by
    rw [PolyTimeFun.comp_apply, Scale.mulPow2F_apply]
    exact PauliSampler.finalCompiler_apply sevenConstant one_le_sevenConstant
      sevenConstant_spec.2.1 7 _
  len lam := LenIntro.lenIntro (M * lam)
  lenProg := LenIntro.lenIntroProg.comp (Scale.mulPow2F kM)
  lenProg_eq lam := by
    rw [PolyTimeFun.comp_apply, Scale.mulPow2F_apply]
    exact LenIntro.lenIntroProg_eq _
  compute := LpIntro.lpIntroProg.comp
    (PolyTimeFun.fst.pair ((Scale.mulPow2F kM).comp PolyTimeFun.snd))
  output := output
  output_sampler _ _ := rfl
  output_len _ _ := rfl
  output_lp V lam := by
    simp only [PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, PolyTimeFun.fst_apply,
      PolyTimeFun.snd_apply, Scale.mulPow2F_apply]
    exact (LpIntro.lpIntroProg_eq V _).symm
  within V lam n := within V lam n
  lp_size := lp_size
  len_total lam n := LenIntro.lenIntro_lenTotal _ n _
  completeness V lam n hV hZ := completeness V lam n hV hZ
  soundness V lam n ε hV hn hε hv := soundness V lam n ε hV hn hε hv

/-- **`TailoredIntrospection 7` is inhabited.** -/
theorem exists_tailoredIntrospection : Nonempty (TailoredIntrospection 7) :=
  ⟨tailoredIntrospection⟩

end MIPRE.Tailored.Intro.Inhabit

end


