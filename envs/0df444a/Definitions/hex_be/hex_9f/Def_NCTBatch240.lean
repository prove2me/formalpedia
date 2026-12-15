-- Prove2me | Definitions.hex_be.hex_9f.Def_NCTBatch240
-- name    : NCTBatch240
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:57:06.77783+00:00
-- url     : https://prove2.me/theorems/be9fe53f-021f-5cc7-91f9-31ebe6b751dd
-- title:
--   Decoding canonical strategies for the explicit game
-- statement:
--   The encoding relates raw questions and canonical answers to the finite game. The decoded strategy and the completeness identities compare these presentations under the prescribed checks.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Introspection/CanonicalComplete.lean
--   Companion modules in the same revision include MIPRE.Background.Introspection.AmbientRawGame, MIPRE.Background.Introspection.DecisionKernelEncoding, MIPRE.Background.Introspection.CanonicalGame, MIPRE.Background.Introspection.DecisionKernelComplete, MIPRE.Background.Introspection.CanonicalDecodedStrategy.

import Definitions.hex_75.hex_5f.Def_NCTBatch235
import Definitions.hex_a6.hex_55.Def_NCTBatch229
import Definitions.hex_8c.hex_a1.Def_NCTBatch213
import Definitions.hex_e2.hex_95.Def_NCTBatch237
import Definitions.hex_d7.hex_8e.Def_NCTBatch143

/- MIPRE.Background.Introspection.AmbientRawGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Restricting the output verifier to its actual typed kernel

The outer answer alphabet is first reduced to the enforced binary cutoff.
Finite graph detyping then gives the same-state typed strategy with its fixed
loss factor, and carries perfect PCC completeness in the other direction.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the restriction is one of
projective strategies in any model, and the value identities hold in every value model.
-/

noncomputable section
namespace MIPRE.Introspection.DecisionCompiler
open Cost CL CL.Detyping CL.Detyping.Program
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

abbrev outerBound (c lam n : ℕ) :=
  answerBound (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n)

abbrev rawPredicate (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (source : Prog × Prog) (lam n : ℕ) :=
  DeciderProgram.typedPredicate (extendedSampler c hc he lam)
    (typedDecider c U (SourceDescriptionCompiler.clamp (source,lam)))
    (constantCutoff (outerBound c lam n)) n

abbrev rawGame (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (source : Prog × Prog) (lam n : ℕ) :=
  typedGame graph (TypeGraph.edges_nonempty QLD.adj (.pauli .X) (.pauli .Z) 7)
    (DeciderProgram.sourceFamily (extendedSampler c hc he lam) n)
    (rawPredicate c hc he U source lam n)

theorem raw_accepts_iff (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    {lam n : ℕ} (V : Verifier 7) (hV : V.IsBounded lam)
    (q r : Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)))
    (a b : Verifier.Answers (outerBound c lam n)) :
    (rawGame c hc he U (V.sampler.prog,V.decider.prog) lam n).D q r a b = true ↔
      DecisionKernel.program U (DecisionKernel.canonicalInput V lam n
        (SourceCompiler.registerBits c lam n) (SourceCompiler.originalBound lam n)
        (PauliSamplerParameters.parameters c lam n) q.1 r.1 (toBits q.2) (toBits r.2) a.val b.val) = true := by
  classical
  change @decide (a.val.length ≤ outerBound c lam n ∧ b.val.length ≤ outerBound c lam n ∧
    (typedDecider c U (SourceDescriptionCompiler.clamp ((V.sampler.prog,V.decider.prog),lam))).Accepts
      n q.1 (toBits q.2) r.1 (toBits r.2) a.val b.val) (Classical.propDecidable _) = true ↔ _
  simp only [decide_eq_true_eq,a.property,b.property,true_and]
  rw [typedDecider_accepts,SourceDescriptionCompiler.clamp_bounded V hV]
  dsimp only [DecisionPreparation.kernelInput]
  rw [show ClockSimulation.indexReader (encode (n,q.1,toBits q.2,r.1,toBits r.2,a.val,b.val)) = n
    from readNat_encode n]
  rfl

/-- Answers beyond the enforced cutoff never help, in every value model. -/
theorem output_val_cutoff (ω : ValueModel) (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) {lam n B : ℕ} (hl : 1 ≤ lam)
    (hn : 1 ≤ n) (hB : outerBound c lam n ≤ B) :
    (output c hc he U source lam).val ω n B =
      (output c hc he U source lam).val ω n (outerBound c lam n) := by
  apply Verifier.val_eq_of_rejects _ ω hB
  intro x y a b hlong hacc
  have hh := (accepts_positive_bounds c U source.1 source.2 hl hn x y a b hacc).2.2
  change a.length ≤ outerBound c lam n ∧ b.length ≤ outerBound c lam n at hh
  rcases hlong with hlong | hlong <;> omega

/-- **The output verifier's value is the reference verifier's at the cutoff**, in every value
model. -/
theorem output_val_eq_reference (ω : ValueModel) (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) {lam n B : ℕ} (hl : 1 ≤ lam)
    (hn : 1 ≤ n) (hB : outerBound c lam n ≤ B) :
    (output c hc he U source lam).val ω n B =
      ω.val ((reference c hc he U source lam n).game n (outerBound c lam n)) := by
  rw [output_val_cutoff ω c hc he U source hl hn hB, val_reference ω c hc he U source hl hn]
  rfl

/-- A perfect typed raw-kernel strategy gives completeness of the actual output. -/
theorem output_hasPerfectPCC_of_raw (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) {lam n B : ℕ}
    (hl : 1 ≤ lam) (hn : 1 ≤ n) (hB : outerBound c lam n ≤ B)
    (S : SyncStrategy (rawGame c hc he U source lam n).doubled)
    (hS : S.IsPCC) (hv : S.value = 1) :
    (output c hc he U source lam).HasPerfectPCC n B := by
  apply Verifier.hasPerfectPCC_of_le _ hB
  apply (hasPerfectPCC_reference c hc he U source hl hn _).mpr
  exact DeciderProgram.verifier_hasPerfectPCC graph (extendedSampler c hc he lam)
    (typedDecider c U (SourceDescriptionCompiler.clamp (source,lam)))
    (constantCutoff (outerBound c lam n))
    (TypeGraph.symmetric QLD.adj (.pauli .X) (.pauli .Z))
    (TypeGraph.edges_nonempty QLD.adj (.pauli .X) (.pauli .Z) 7)
    (by decide) (typedDecider_total c U _) n S hS hv

def detypingLoss : ℝ := (16 : ℝ) ^ Fintype.card DecisionKernel.Label

theorem detypingLoss_nonneg : 0 ≤ detypingLoss := pow_nonneg (by norm_num) _

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- **A strategy for the reference verifier's game restricts to a typed raw strategy**, in the
same model, with the detyping loss. With `output_val_eq_reference`, a value of the output
verifier above `1 - ε` in a value model approached by projective strategies gives such a raw
strategy of failure at most `detypingLoss * ε`. -/
theorem exists_raw_failure_le (c : ℕ) (hc : 1 ≤ c) (he : Even c)
    (U : ClockedUniversalMachine) (source : Prog × Prog) {lam n : ℕ}
    {M : BipartiteModel 𝒞 𝒜 ℬ}
    (S : M.ProjStrat ((reference c hc he U source lam n).game n (outerBound c lam n)))
    {ε : ℝ} (hS : 1 - S.value ≤ ε) :
    ∃ R : M.ProjStrat (rawGame c hc he U source lam n), 1 - R.value ≤ detypingLoss * ε := by
  refine ⟨DeciderProgram.restrictAmbient graph (extendedSampler c hc he lam)
    (typedDecider c U (SourceDescriptionCompiler.clamp (source,lam)))
    (constantCutoff (outerBound c lam n))
    (TypeGraph.edges_nonempty QLD.adj (.pauli .X) (.pauli .Z) 7)
    (by decide) (typedDecider_total c U _) n S, ?_⟩
  have hr := DeciderProgram.restrictAmbient_failure_le graph (extendedSampler c hc he lam)
    (typedDecider c U (SourceDescriptionCompiler.clamp (source,lam)))
    (constantCutoff (outerBound c lam n))
    (TypeGraph.symmetric QLD.adj (.pauli .X) (.pauli .Z))
    (TypeGraph.edges_nonempty QLD.adj (.pauli .X) (.pauli .Z) 7)
    (by decide) (typedDecider_total c U _) n S
  exact hr.trans (mul_le_mul_of_nonneg_left hS detypingLoss_nonneg)

end MIPRE.Introspection.DecisionCompiler

end
end

/- MIPRE.Background.Introspection.DecisionKernelEncoding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Encoding finite honest answers for the actual decision kernel -/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel.Answer
open Cost SAT
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

/-- Forget only the finite source-answer bound and encode the Pauli payload.
All three full-register auxiliary formats retain their exact coordinates. -/
def toRaw {k m Q R : ℕ} (E : BinField k)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) (Verifier.Answers R) (QLD.Answer E.carrier m 1)) :
    ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr :=
  ParsedAnswer.mapPauli (fun _ => QLD.PauliAnswerProgram.answerBits E)
    (Sum.inl (QLD.Ty.pauli .X) : Label) (ParsedAnswer.mapAnswer Subtype.val a)

def bits {k m Q R : ℕ} (E : BinField k)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) (Verifier.Answers R) (QLD.Answer E.carrier m 1)) : BitStr :=
  AuxiliaryAnswer.bits (toRaw E a)

@[simp] theorem toRaw_pauli {k m Q R : ℕ} (E : BinField k) (a : QLD.Answer E.carrier m 1) :
    toRaw (Q := Q) (R := R) E (.pauli a) = .pauli (QLD.PauliAnswerProgram.answerBits E a) := rfl

theorem toRaw_eq_map {k m Q R : ℕ} (E : BinField k) (T : Label)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) (Verifier.Answers R) (QLD.Answer E.carrier m 1)) :
    toRaw E a = ParsedAnswer.mapPauli (fun _ => QLD.PauliAnswerProgram.answerBits E) T
      (ParsedAnswer.mapAnswer Subtype.val a) := by cases a <;> rfl

/-- Pauli format is the actual question's finite answer constructor condition. -/
def PauliFormatted (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j Q R : ℕ)
    (T : Label) (x : BitStr)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) (Verifier.Answers R)
      (QLD.Answer (shoupBinField k hk).carrier (2^j) 1)) : Prop :=
  ∀ t c, T = .inl t → a = .pauli c →
    (QLD.PauliBinaryProgram.questionOfBits k hk hodd j t x).fmtOk c = true

theorem parser_answerBits {k m : ℕ} (E : BinField k) (hk : 1 ≤ k)
    (q : QLD.Question E.carrier m) (a : QLD.Answer E.carrier m 1)
    (ha : q.fmtOk a = true) :
    (QLD.PauliAnswerProgram.parser
      (q.ty,unary m,unary k,unary 1,QLD.PauliAnswerProgram.answerBits E a)).1 = true := by
  rw [QLD.PauliAnswerProgram.parser_answerBits E hk q a ha]

theorem rawProject_answerBits (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (j m : ℕ) (W : QLD.Bas) (q : QLD.Question (shoupBinField k hk).carrier m)
    (a : QLD.Answer (shoupBinField k hk).carrier m 1)
    (hq : q.ty = .pauli W) (ha : q.fmtOk a = true) :
    rawProject (unary k,unary j,unary m) (2^m*k)
      (QLD.PauliAnswerProgram.answerBits (shoupBinField k hk) a) =
      pauliProject (shoupSelfDualNormalBasis k hk hodd) a := by
  have hv := parser_answerBits (shoupBinField k hk) hk q a ha
  rw [hq] at hv
  rw [rawProject_pauliDecode k hk hodd j m W _ hv]
  simp only [pauliDecode, pauliLabel]
  rw [← hq, QLD.PauliAnswerProgram.decodeBits_answerBits (shoupBinField k hk) hk q a ha]

@[simp] theorem fits_toRaw {k m Q R : ℕ} (E : BinField k) (T : Label)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) (Verifier.Answers R) (QLD.Answer E.carrier m 1)) :
    TypedPredicate.fits T (toRaw E a) = TypedPredicate.fits T a := by
  rcases T with p | ⟨t,w⟩
  · cases a <;> rfl
  · cases t <;> cases a <;> rfl

theorem answerBound_toRaw {k m Q R : ℕ} (E : BinField k)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) (Verifier.Answers R) (QLD.Answer E.carrier m 1)) :
    AuxiliaryDecision.answerBound R (toRaw E a) := by
  cases a with
  | pauli a | hide y yp x => trivial
  | pair y a | read y yp a => exact a.property

theorem prefixGuard_toRaw {k m Q R : ℕ} (E : BinField k)
    (L : Bool → CL.CLFun CL.𝔽₂ (Fin Q) 7) (T : Label)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) (Verifier.Answers R) (QLD.Answer E.carrier m 1)) :
    PrefixGuard.holds L T (toRaw E a) ↔ PrefixGuard.holds L T a := by
  rcases T with p | ⟨t,w⟩
  · cases a <;> rfl
  · cases t <;> cases a <;> rfl

theorem flatten_vecBits_length {k m : ℕ} (E : BinField k) (v : Fin m → E.carrier) :
    (E.vecBits v).flatten.length = m*k := by
  have hf (rows : List BitStr) (h : ∀ row ∈ rows, row.length = k) :
      rows.flatten.length = rows.length*k := by
    induction rows with
    | nil => simp
    | cons row rows ih =>
      rw [List.flatten_cons, List.length_append, h row (by simp),
        ih (fun x hx => h x (by simp [hx])), List.length_cons]
      ring
  simpa only [E.length_vecBits] using hf (E.vecBits v) (fun row hr => E.width_vecBits v hr)

/-- All semantic Pauli constructors have short encodings at degree one,
including constructors excluded by the eventual question format. -/
theorem pauliBits_length_le {k m : ℕ} (E : BinField k) (hm : 1 ≤ m)
    (hQ : 3 ≤ 2^m*k) (a : QLD.Answer E.carrier m 1) :
    (QLD.PauliAnswerProgram.answerBits E a).length ≤ 2^m*k := by
  have hp : m+1 ≤ 2^m := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := m))
  have h2 : 2 ≤ (2 : ℕ)^m :=
    Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ)) hm
  have h1 : 1 ≤ (2 : ℕ)^m := Nat.one_le_pow _ _ (by decide)
  cases a with
  | val a =>
    simpa only [QLD.PauliAnswerProgram.answerBits, QLD.PauliAnswerProgram.answerRows,
      List.flatten_cons, List.flatten_nil, List.append_nil, E.length_toBits, one_mul] using
      Nat.mul_le_mul_right k h1
  | apoly a =>
    simpa only [QLD.PauliAnswerProgram.answerBits, QLD.PauliAnswerProgram.answerRows,
      flatten_vecBits_length] using Nat.mul_le_mul_right k h2
  | dpoly a =>
    simpa only [QLD.PauliAnswerProgram.answerBits, QLD.PauliAnswerProgram.answerRows,
      flatten_vecBits_length, mul_one] using Nat.mul_le_mul_right k hp
  | pauliAns a =>
    simp only [QLD.PauliAnswerProgram.answerBits, QLD.PauliAnswerProgram.answerRows,
      flatten_vecBits_length, le_refl]
  | bit a => simpa [QLD.PauliAnswerProgram.answerBits, QLD.PauliAnswerProgram.answerRows] using
      (show 1 ≤ 2^m*k by omega)
  | bitPair a => simpa [QLD.PauliAnswerProgram.answerBits, QLD.PauliAnswerProgram.answerRows] using
      (show 2 ≤ 2^m*k by omega)
  | bitTriple a =>
    simpa [QLD.PauliAnswerProgram.answerBits, QLD.PauliAnswerProgram.answerRows,
      List.ofFn_succ] using hQ

/-- Every finite honest answer lies below the actual compiler's outer cutoff. -/
theorem bits_length_le_cutoff {k m R : ℕ} (E : BinField k) (hm : 1 ≤ m)
    (hQ : 4 ≤ 2^m*k) (hR : 3*R ≤ 2^m*k)
    (a : ParsedAnswer (Fin (2^m*k) → CL.𝔽₂) (Verifier.Answers R) (QLD.Answer E.carrier m 1)) :
    (bits E a).length ≤ DecisionCompiler.answerBound (2^m*k) R := by
  have hcut : 8*(2^m*k) ≤ DecisionCompiler.answerBound (2^m*k) R := by
    unfold DecisionCompiler.answerBound
    exact Nat.mul_le_mul_left 8 ((le_max_left _ _).trans (le_max_right _ _))
  apply le_trans _ hcut
  cases a with
  | pauli a => exact (pauliBits_length_le E hm (by omega) a).trans (by omega)
  | pair y a =>
    change (AnswerParser.pairBits (CL.toBits y) a.val).length ≤ _
    exact (AnswerParser.pairBits_lt_outer _ _ hQ hR _ _ (CL.length_toBits _) a.property).le
  | read y yp a =>
    change (AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) a.val).length ≤ _
    exact (AnswerParser.readBits_lt_outer _ _ hQ hR _ _ _
      (CL.length_toBits _) (CL.length_toBits _) a.property).le
  | hide y yp x =>
    change (AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) (CL.toBits x)).length ≤ _
    exact (AnswerParser.hideBits_lt_outer _ hQ _ _ _
      (CL.length_toBits _) (CL.length_toBits _) (CL.length_toBits _)).le

end MIPRE.Introspection.DecisionKernel.Answer
end

end

/- MIPRE.Background.Introspection.CanonicalGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # The finite game at the compiler's canonical parameters

These definitions use the executable field, basis, selector, and register
numbering. The original answers retain their bounded finite alphabet.
-/

noncomputable section
namespace MIPRE.Introspection.CanonicalGame
open CL SourceCompiler PauliSamplerParameters QLD.PauliCL.ExplicitSeed

local instance power_neZero (c lam n : ℕ) : NeZero (registerPower c lam n) :=
  ⟨by have := registerPower_pos c lam n; omega⟩

abbrev field (c lam n : ℕ) := SAT.shoupBinField (fieldBits c lam n) (fieldBits_pos c lam n)

abbrev basis (c : ℕ) (he : Even c) (lam n : ℕ) :=
  SAT.shoupSelfDualNormalBasis (fieldBits c lam n) (fieldBits_pos c lam n) (fieldBits_odd he lam n)

abbrev selector (c : ℕ) (hc : 1 ≤ c) (lam n : ℕ) :=
  SeedProgram.selector (field c lam n) (selectorBits c lam n)
    (selectorBits_le_fieldBits hc lam n)

abbrev permutation (c lam n : ℕ) := seedPermutation (field c lam n)

theorem divides (c : ℕ) (hc : 1 ≤ c) (lam n : ℕ) :
    registerPower c lam n ∣ Fintype.card (field c lam n).carrier :=
  dyadic_divides (field c lam n) (selectorBits c lam n) (selectorBits_le_fieldBits hc lam n)

theorem selector_eq (c : ℕ) (hc : 1 ≤ c) (lam n : ℕ) (s : (field c lam n).carrier) :
    LIDT.CL.chi (divides c hc lam n) (permutation c lam n s) = selector c hc lam n s :=
  chi_seedPermutation (field c lam n) (selectorBits c lam n)
    (selectorBits_le_fieldBits hc lam n) (divides c hc lam n) s

abbrev numbering (c lam n : ℕ) :=
  (QLD.PauliFullAnswerProgram.registerNumbering (registerPower c lam n) (fieldBits c lam n)).symm

abbrev quotient (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam n : ℕ)
    (V : Verifier 7) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n) :=
  NumberedComplete.game (d := 1) (numbering c lam n) (AuxiliaryDecision.padded V hs)
    (VerifierSource.paddedPredicate V hs ((2^n)^lam)) (divides c hc lam n)
    (basis c he lam n) (selector c hc lam n) (permutation c lam n)

abbrev guarded (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam n : ℕ)
    (V : Verifier 7) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n) :=
  PrefixGuard.game (AuxiliaryDecision.padded V hs) Prod.fst (quotient c hc he lam n V hs)

/-- The finite honest strategy has every support certificate used by the
executable prefix and source-output guards. -/
theorem exists_perfectPCC (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam n : ℕ)
    (V : Verifier 7) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (hV : V.HasPerfectPCC (2^n) ((2^n)^lam)) :
    ∃ S : SyncStrategy (guarded c hc he lam n V hs).doubled,
      S.IsPCC ∧ S.value = 1 ∧
      (∀ q a, S.P.M q a ≠ 0 → PrefixGuard.holds (AuxiliaryDecision.padded V hs) q.2.1 a) ∧
      (∀ side w payload y a,
        S.P.M (side,.inr (.introspect,w),payload) (.pair y a) ≠ 0 →
        ∃ x, (AuxiliaryDecision.padded V hs w).eval x = y) ∧
      (∀ side t payload a,
        S.P.M (side,.inl t,payload) (.pauli a) ≠ 0 →
        (binaryDecode (permutation c lam n) (basis c he lam n) t payload).fmtOk a = true) := by
  obtain ⟨R,hR,hv⟩ := VerifierSource.padded_hasPerfectPCC V hs hV
  obtain ⟨S,hS,hvS,_,hg,hi,hp⟩ := NumberedComplete.exists_perfectPCC_with_format (d := 1)
    (numbering c lam n) (AuxiliaryDecision.padded V hs)
    (VerifierSource.paddedPredicate V hs ((2^n)^lam)) (divides c hc lam n)
    (basis c he lam n) (selector c hc lam n) (permutation c lam n) R
    (SAT.shoupSelfDualNormalBasis_selfDual _ _ _) (selector_eq c hc lam n)
    (by decide) (AuxiliaryDecision.padded_supported V hs) hR hv
  exact ⟨S,hS,hvS,hg,hi,hp⟩

end MIPRE.Introspection.CanonicalGame

end
end

/- MIPRE.Background.Introspection.DecisionKernelComplete -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Honest completeness of the actual decision kernel -/

noncomputable section
namespace MIPRE.Introspection.DecisionKernel
open Cost Cost.PolyTimeFun SAT
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

theorem mapAnswer_pauli {V A B PA : Type*} (f : A → B)
    (a : ParsedAnswer V A PA) (c : PA) :
    ParsedAnswer.mapAnswer f a = .pauli c ↔ a = .pauli c := by
  cases a <;> simp [ParsedAnswer.mapAnswer]

theorem toRaw_pauli_inv {k m Q R : ℕ} (E : BinField k)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) (Verifier.Answers R) (QLD.Answer E.carrier m 1))
    (c : BitStr) (h : Answer.toRaw E a = .pauli c) :
    ∃ d, a = .pauli d ∧ c = QLD.PauliAnswerProgram.answerBits E d := by
  cases a <;> cases h
  exact ⟨_,rfl,rfl⟩

/-- Encoding bounded source answers and legal Pauli answers preserves every
accepted semantic quotient comparison. -/
theorem encoded_quotient {lam n : ℕ} (V : Verifier 7)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ)
    (hm : 2^j ∣ Fintype.card (shoupBinField k hk).carrier)
    (hs : V.sampler.dim (2^n) ≤ 2^(2^j)*k)
    (T U : Label) (x y : BitStr)
    (a b : ParsedAnswer (Fin (2^(2^j)*k) → CL.𝔽₂) (Verifier.Answers ((2^n)^lam))
      (QLD.Answer (shoupBinField k hk).carrier (2^j) 1))
    (ha : Answer.PauliFormatted k hk hodd j _ _ T x a)
    (hb : Answer.PauliFormatted k hk hodd j _ _ U y b)
    (h : AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
      (Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd))
      (finiteSourcePredicate V hs) (finitePauliCheck k hk hodd j hm x y) T U a b = true) :
    AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
      (Answer.rawProject (unary k,unary j,unary (2^j)) (2^(2^j)*k))
      (AuxiliaryDecision.sourcePredicate V hs) (rawPauliCheck k hk hodd j hm x y) T U
      (Answer.toRaw (shoupBinField k hk) a) (Answer.toRaw (shoupBinField k hk) b) = true := by
  let E := shoupBinField k hk
  let a₁ := ParsedAnswer.mapAnswer Subtype.val a
  let b₁ := ParsedAnswer.mapAnswer Subtype.val b
  have h₁ : AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
      (Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd))
      (AuxiliaryDecision.sourcePredicate V hs) (finitePauliCheck k hk hodd j hm x y)
      T U a₁ b₁ = true := by
    exact AuxiliaryQuotient.check_mapAnswer (AuxiliaryDecision.padded V hs) (.pauli .X)
      (.pauli .Z) (Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd))
      (finiteSourcePredicate V hs) (AuxiliaryDecision.sourcePredicate V hs) Subtype.val
      (finitePauliCheck k hk hodd j hm x y) T U a b
      (fun _ _ _ _ _ _ hd => hd) (fun _ _ _ _ _ _ hd => hd) h
  rw [Answer.toRaw_eq_map E T, Answer.toRaw_eq_map E U]
  apply AuxiliaryQuotient.check_mapPauli (AuxiliaryDecision.padded V hs) (.pauli .X)
    (.pauli .Z) (Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd))
    (Answer.rawProject (unary k,unary j,unary (2^j)) (2^(2^j)*k))
    (AuxiliaryDecision.sourcePredicate V hs) (fun _ => QLD.PauliAnswerProgram.answerBits E)
    (finitePauliCheck k hk hodd j hm x y) (rawPauliCheck k hk hodd j hm x y)
    T U a₁ b₁ _ _ _ h₁
  · intro p c hp ht hc
    have hf := ha p c ht ((mapAnswer_pauli Subtype.val a c).mp hc)
    rcases hp with rfl | rfl
    all_goals exact (Answer.rawProject_answerBits k hk hodd j (2^j) _ _ c
      (Answer.questionOfBits_ty k hk hodd j _ x) hf)
  · intro p c hp hu hc
    have hf := hb p c hu ((mapAnswer_pauli Subtype.val b c).mp hc)
    rcases hp with rfl | rfl
    all_goals exact (Answer.rawProject_answerBits k hk hodd j (2^j) _ _ c
      (Answer.questionOfBits_ty k hk hodd j _ y) hf)
  · intro p q c d ht hu hc hd hD
    have hfc := ha p c ht ((mapAnswer_pauli Subtype.val a c).mp hc)
    have hfd := hb q d hu ((mapAnswer_pauli Subtype.val b d).mp hd)
    have hec := QLD.PauliAnswerProgram.decodeBits_answerBits E hk
      (QLD.PauliBinaryProgram.questionOfBits k hk hodd j p x) c hfc
    have hed := QLD.PauliAnswerProgram.decodeBits_answerBits E hk
      (QLD.PauliBinaryProgram.questionOfBits k hk hodd j q y) d hfd
    rw [Answer.questionOfBits_ty] at hec hed
    dsimp only [E] at hec hed
    simpa only [rawPauliCheck, E, hec, hed, finitePauliCheck] using hD

theorem guarded_pauli (W : ClockedUniversalMachine)
    (ctx : AuxiliarySource.Context) (bounds : AuxiliaryDecision.Bounds)
    (t u : QLD.Ty) (a b : BitStr) (h : t = u → a = b) :
    AuxiliaryDecision.guarded W (.pauli .X) (.pauli .Z) project
      ((ctx,bounds),(.inl t,a),(.inl u,b)) = true := by
  apply (AuxiliaryDecision.guarded_iff W (.pauli .X) (.pauli .Z) project _).mpr
  refine ⟨?_,?_,?_⟩
  · exact AuxiliaryPrefixGuard.program_pauli W ctx bounds.1.1 t a
  · exact AuxiliaryPrefixGuard.program_pauli W ctx bounds.1.1 u b
  · apply (AuxiliaryDecision.check_iff W (.pauli .X) (.pauli .Z) project _).mpr
    refine ⟨?_,?_,?_,?_,?_⟩
    · rw [AuxiliaryDecision.format_apply]; rfl
    · rw [AuxiliaryDecision.format_apply]; rfl
    · intro he
      exact h (Sum.inl.inj he)
    · rw [AuxiliaryDecision.directed_apply]
      rfl
    · rw [AuxiliaryDecision.directed_apply]
      rfl

/-- The auxiliary part needs a full zero prefix only when one endpoint has
an auxiliary answer; Pauli-only pairs reduce to their byte consistency check. -/
theorem auxiliary_encoded_complete (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ)
    (hm : 2^j ∣ Fintype.card (shoupBinField k hk).carrier)
    (hs : V.sampler.dim (2^n) ≤ 2^(2^j)*k)
    (hQ : 4 ≤ 2^(2^j)*k) (hR : 3*((2^n)^lam) ≤ 2^(2^j)*k)
    (T U : Label) (x y : BitStr)
    (a b : ParsedAnswer (Fin (2^(2^j)*k) → CL.𝔽₂) (Verifier.Answers ((2^n)^lam))
      (QLD.Answer (shoupBinField k hk).carrier (2^j) 1))
    (ha : Answer.PauliFormatted k hk hodd j _ _ T x a)
    (hb : Answer.PauliFormatted k hk hodd j _ _ U y b)
    (hga : PrefixGuard.holds (AuxiliaryDecision.padded V hs) T a)
    (hgb : PrefixGuard.holds (AuxiliaryDecision.padded V hs) U b)
    (hsa : AuxiliaryDecision.sourceOutput (V.sampler.dim (2^n)) T (Answer.toRaw (shoupBinField k hk) a))
    (hsb : AuxiliaryDecision.sourceOutput (V.sampler.dim (2^n)) U (Answer.toRaw (shoupBinField k hk) b))
    (h : AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
      (Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd))
      (finiteSourcePredicate V hs) (finitePauliCheck k hk hodd j hm x y) T U a b = true) :
    auxiliary W (canonicalInput V lam n (2^(2^j)*k) ((2^n)^lam)
      (unary k,unary j,unary (2^j)) T U x y
      (Answer.bits (shoupBinField k hk) a) (Answer.bits (shoupBinField k hk) b)) = true := by
  let E := shoupBinField k hk
  let p : PauliSamplerParameters.Parameters := (unary k,unary j,unary (2^j))
  let Q := 2^(2^j)*k
  let R := (2^n)^lam
  let a₀ := Answer.toRaw E a
  let b₀ := Answer.toRaw E b
  have he := encoded_quotient V k hk hodd j hm hs T U x y a b ha hb h
  have hf := he
  simp only [AuxiliaryQuotient.check, Bool.and_eq_true] at hf
  have hfa := hf.1.1.1.1.1
  have hfb := hf.1.1.1.1.2
  have hcap (hab : Q ≤ (Answer.bits E a).length + (Answer.bits E b).length) :
      auxiliary W (canonicalInput V lam n Q R p T U x y (Answer.bits E a) (Answer.bits E b)) = true := by
    simp only [auxiliary, comp_apply]
    rw [auxiliaryInput_canonical W V hV hn Q R p T U x y _ _ hab]
    apply AuxiliaryDecision.guarded_complete W (.pauli .X) (.pauli .Z) project
      V hV hn hs hQ hR (Answer.rawProject p Q) (rawPauliCheck k hk hodd j hm x y)
      T U a₀ b₀ (Answer.answerBound_toRaw E a) (Answer.answerBound_toRaw E b)
      ((Answer.prefixGuard_toRaw E _ T a).mpr hga)
      ((Answer.prefixGuard_toRaw E _ U b).mpr hgb) hsa hsb _ _ he
    · intro t c ht hT hac
      have horig := toRaw_pauli_inv E a c hac
      obtain ⟨d,had,rfl⟩ := horig
      have hfmt := ha t d hT had
      subst a
      have hv := Answer.parser_answerBits E hk _ d hfmt
      rw [Answer.questionOfBits_ty] at hv
      subst T
      rcases ht with rfl | rfl
      all_goals exact project_rawProject_canonical V lam n R k hk hodd j (2^j) _ U _ _ hv
    · intro t c ht hU hbc
      have horig := toRaw_pauli_inv E b c hbc
      obtain ⟨d,hbd,rfl⟩ := horig
      have hfmt := hb t d hU hbd
      subst b
      have hv := Answer.parser_answerBits E hk _ d hfmt
      rw [Answer.questionOfBits_ty] at hv
      subst U
      rcases ht with rfl | rfl
      all_goals exact project_rawProject_canonical V lam n R k hk hodd j (2^j) _ T _ _ hv
  rcases T with t | ⟨t,w⟩
  · rcases U with u | ⟨u,v⟩
    · simp only [auxiliary, comp_apply, auxiliaryInput_apply]
      obtain ⟨ht,hu,ha',hb'⟩ := canonicalInput_fields V lam n Q R p (.inl t) (.inl u)
        x y (Answer.bits E a) (Answer.bits E b)
      rw [ht,hu,ha',hb']
      apply guarded_pauli
      intro htu
      subst u
      have hab := hf.1.1.1.2
      simp only [↓reduceIte, decide_eq_true_eq] at hab
      exact congrArg AuxiliaryAnswer.bits hab
    · apply hcap
      have hv := AuxiliaryDecision.valid_bits (.inr (u,v)) b₀ hfb (Answer.answerBound_toRaw E b)
      have hl := AuxiliaryAnswer.valid_aux_length R u v (Answer.bits E b) hv
      omega
  · apply hcap
    have hv := AuxiliaryDecision.valid_bits (.inr (t,w)) a₀ hfa (Answer.answerBound_toRaw E a)
    have hl := AuxiliaryAnswer.valid_aux_length R t w (Answer.bits E a) hv
    omega

/-- The complete executable kernel accepts the honest finite encodings.
All hypotheses concern the semantic game or the honest outcome support. -/
theorem program_complete (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (hj : j ≤ k)
    (hm : 2^j ∣ Fintype.card (shoupBinField k hk).carrier)
    (hs : V.sampler.dim (2^n) ≤ 2^(2^j)*k)
    (hQ : 4 ≤ 2^(2^j)*k) (hR : 3*((2^n)^lam) ≤ 2^(2^j)*k)
    (T U : Label) (x y : BitStr)
    (hx : x.length = (3*2^j+3)*k) (hy : y.length = (3*2^j+3)*k)
    (a b : ParsedAnswer (Fin (2^(2^j)*k) → CL.𝔽₂) (Verifier.Answers ((2^n)^lam))
      (QLD.Answer (shoupBinField k hk).carrier (2^j) 1))
    (ha : Answer.PauliFormatted k hk hodd j _ _ T x a)
    (hb : Answer.PauliFormatted k hk hodd j _ _ U y b)
    (hga : PrefixGuard.holds (AuxiliaryDecision.padded V hs) T a)
    (hgb : PrefixGuard.holds (AuxiliaryDecision.padded V hs) U b)
    (hsa : AuxiliaryDecision.sourceOutput (V.sampler.dim (2^n)) T (Answer.toRaw (shoupBinField k hk) a))
    (hsb : AuxiliaryDecision.sourceOutput (V.sampler.dim (2^n)) U (Answer.toRaw (shoupBinField k hk) b))
    (h : AuxiliaryQuotient.check (AuxiliaryDecision.padded V hs) (.pauli .X) (.pauli .Z)
      (Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd))
      (finiteSourcePredicate V hs) (finitePauliCheck k hk hodd j hm x y) T U a b = true) :
    program W (canonicalInput V lam n (2^(2^j)*k) ((2^n)^lam)
      (unary k,unary j,unary (2^j)) T U x y
      (Answer.bits (shoupBinField k hk) a) (Answer.bits (shoupBinField k hk) b)) = true := by
  let E := shoupBinField k hk
  let p : PauliSamplerParameters.Parameters := (unary k,unary j,unary (2^j))
  let Q := 2^(2^j)*k
  let R := (2^n)^lam
  have hf := h
  simp only [AuxiliaryQuotient.check, Bool.and_eq_true] at hf
  have hfa := hf.1.1.1.1.1
  have hfb := hf.1.1.1.1.2
  have hva (t : QLD.Ty) (ht : T = .inl t) :
      QLD.PauliBinaryProgram.endpointValid (p,t,x,Answer.bits E a) = true := by
    subst T
    cases a <;> simp only [TypedPredicate.fits, Bool.false_eq_true] at hfa
    rename_i c
    have hv := Answer.parser_answerBits E hk _ c (ha t c rfl rfl)
    rw [Answer.questionOfBits_ty] at hv
    exact hv
  have hvb (u : QLD.Ty) (hu : U = .inl u) :
      QLD.PauliBinaryProgram.endpointValid (p,u,y,Answer.bits E b) = true := by
    subst U
    cases b <;> simp only [TypedPredicate.fits, Bool.false_eq_true] at hfb
    rename_i c
    have hv := Answer.parser_answerBits E hk _ c (hb u c rfl rfl)
    rw [Answer.questionOfBits_ty] at hv
    exact hv
  apply (program_iff W _).mpr
  refine ⟨canonical_canonicalInput _ _ _ _ _ _ _ _ _ _ _ _,?_,?_,?_,?_,
    auxiliary_encoded_complete W V hV hn k hk hodd j hm hs hQ hR T U x y a b
      ha hb hga hgb hsa hsb h⟩
  · rw [questionLengths_canonicalInput]
    simpa only [length_unary] using And.intro hx hy
  · rcases T with t | ⟨t,w⟩
    · rw [leftPauliFormat_canonicalInput]
      exact hva t rfl
    · simp only [leftPauliFormat, PolyTimeFun.ite_apply, leftIsPauli, comp_apply,
        finiteFunction_apply, leftType, raw, canonicalInput, fst_apply,
        leftLabelField_encode, isPauli, Bool.false_eq_true, ↓reduceIte, const_apply]
  · rcases U with u | ⟨u,v⟩
    · rw [rightPauliFormat_canonicalInput]
      exact hvb u rfl
    · simp only [rightPauliFormat, PolyTimeFun.ite_apply, rightIsPauli, comp_apply,
        finiteFunction_apply, rightType, raw, canonicalInput, fst_apply,
        rightLabelField_encode, isPauli, Bool.false_eq_true, ↓reduceIte, const_apply]
  · rcases T with t | ⟨t,w⟩ <;> rcases U with u | ⟨u,v⟩
    case inl.inl =>
      rw [pauli_canonicalInput, QLD.PauliBinaryProgram.program_ofBits_iff k hk hodd j hj hm
        t u x y _ _ hx hy]
      refine ⟨hva t rfl,hvb u rfl,?_⟩
      cases a <;> simp only [TypedPredicate.fits, Bool.false_eq_true] at hfa
      cases b <;> simp only [TypedPredicate.fits, Bool.false_eq_true] at hfb
      rename_i c d
      have hec := QLD.PauliAnswerProgram.decodeBits_answerBits E hk
        (QLD.PauliBinaryProgram.questionOfBits k hk hodd j t x) c (ha t c rfl rfl)
      have hed := QLD.PauliAnswerProgram.decodeBits_answerBits E hk
        (QLD.PauliBinaryProgram.questionOfBits k hk hodd j u y) d (hb u d rfl rfl)
      rw [Answer.questionOfBits_ty] at hec hed
      dsimp only [E] at hec hed
      simpa only [Answer.bits, Answer.toRaw, ParsedAnswer.mapAnswer, ParsedAnswer.mapPauli,
        AuxiliaryAnswer.bits, hec, hed, finitePauliCheck] using hf.1.1.2
    all_goals simp only [pauli, PolyTimeFun.ite_apply, AuxiliaryProgram.andCheck_iff,
      leftIsPauli, rightIsPauli, comp_apply, finiteFunction_apply, leftType, rightType,
      raw, canonicalInput, fst_apply, leftLabelField_encode, rightLabelField_encode,
      isPauli, Bool.false_eq_true, true_and, and_false, false_and, ↓reduceIte, const_apply]

/-- The accepted finite pair can be supplied directly from the numbered
quotient game used by the honest strategy construction. -/
theorem program_complete_numbered (W : ClockedUniversalMachine) {lam n : ℕ}
    (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) (j : ℕ) (hj : j ≤ k)
    (hm : 2^j ∣ Fintype.card (shoupBinField k hk).carrier)
    (hs : V.sampler.dim (2^n) ≤ 2^(2^j)*k)
    (hQ : 4 ≤ 2^(2^j)*k) (hR : 3*((2^n)^lam) ≤ 2^(2^j)*k)
    (χ : (shoupBinField k hk).carrier → Fin (2^j))
    (T U : Label) (x y : Fin ((3*2^j+3)*k) → CL.𝔽₂)
    (a b : ParsedAnswer (Fin (2^(2^j)*k) → CL.𝔽₂) (Verifier.Answers ((2^n)^lam))
      (QLD.Answer (shoupBinField k hk).carrier (2^j) 1))
    (ha : Answer.PauliFormatted k hk hodd j _ _ T (CL.toBits x) a)
    (hb : Answer.PauliFormatted k hk hodd j _ _ U (CL.toBits y) b)
    (hga : PrefixGuard.holds (AuxiliaryDecision.padded V hs) T a)
    (hgb : PrefixGuard.holds (AuxiliaryDecision.padded V hs) U b)
    (hsa : AuxiliaryDecision.sourceOutput (V.sampler.dim (2^n)) T (Answer.toRaw (shoupBinField k hk) a))
    (hsb : AuxiliaryDecision.sourceOutput (V.sampler.dim (2^n)) U (Answer.toRaw (shoupBinField k hk) b))
    (h : (NumberedComplete.game (d := 1)
      (QLD.PauliFullAnswerProgram.registerNumbering (2^j) k).symm
      (AuxiliaryDecision.padded V hs) (finiteSourcePredicate (R := (2^n)^lam) V hs)
      hm (shoupSelfDualNormalBasis k hk hodd) χ
      (QLD.PauliCL.ExplicitSeed.seedPermutation (shoupBinField k hk))).D (T,x) (U,y) a b = true) :
    program W (canonicalInput V lam n (2^(2^j)*k) ((2^n)^lam)
      (unary k,unary j,unary (2^j)) T U (CL.toBits x) (CL.toBits y)
      (Answer.bits (shoupBinField k hk) a) (Answer.bits (shoupBinField k hk) b)) = true := by
  apply program_complete W V hV hn k hk hodd j hj hm hs hQ hR T U
    (CL.toBits x) (CL.toBits y) (CL.length_toBits x) (CL.length_toBits y)
    a b ha hb hga hgb hsa hsb
  have hp : Answer.pauliProject (shoupSelfDualNormalBasis k hk hodd) =
      NumberedComplete.project (d := 1)
        (QLD.PauliFullAnswerProgram.registerNumbering (2^j) k).symm
        (shoupSelfDualNormalBasis k hk hodd) := by
    funext a
    exact pauliProject_eq_numbered _ a
  have hDP : finitePauliCheck k hk hodd j hm (CL.toBits x) (CL.toBits y) =
      fun T U => ExplicitGame.pauliCheck (d := 1) hm
        (QLD.PauliCL.ExplicitSeed.seedPermutation (shoupBinField k hk))
        (shoupSelfDualNormalBasis k hk hodd) T U x y := by
    funext T U
    exact finitePauliCheck_toBits k hk hodd j hm x y T U
  rw [hp,hDP]
  exact h

end MIPRE.Introspection.DecisionKernel
end

end

/- MIPRE.Background.Introspection.CanonicalDecodedStrategy -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Decoding the actual compiled strategy into the canonical finite game

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): decoding is question-dependent
answer merging of a projective strategy in any model (`ProjStrat.mergeAnswersByQuestion`), so the
decoded strategy lives in the same model.
-/

noncomputable section
namespace MIPRE.Introspection.CanonicalDecoded
open CL Cost SourceCompiler PauliSamplerParameters DecisionCompiler Classical
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

abbrev Question (c lam n : ℕ) :=
  CL.Detyping.Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n))

/-- Decode each bounded binary answer according to its own question type. -/
def decode (c lam n : ℕ) (q : Question c lam n)
    (a : Verifier.Answers (outerBound c lam n)) :=
  DecisionKernel.Answer.decode (CanonicalGame.field c lam n) (registerPower c lam n)
    (registerBits c lam n) ((2^n)^lam) q.1 a.val

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}

abbrev strategy (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (lam n : ℕ) (V : Verifier 7) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (S : M.ProjStrat (rawGame c hc he U (V.sampler.prog,V.decider.prog) lam n)) :=
  S.mergeAnswersByQuestion (CanonicalGame.quotient c hc he lam n V hs)
    (decode c lam n) (decode c lam n)

/-- Kernel acceptance is preserved by this total, finite answer decoding. -/
theorem accepts (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    {lam n : ℕ} (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hc2 : 2 ≤ c) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (q r : Question c lam n) (a b : Verifier.Answers (outerBound c lam n))
    (h : (rawGame c hc he U (V.sampler.prog,V.decider.prog) lam n).D q r a b = true) :
    (CanonicalGame.quotient c hc he lam n V hs).D q r
      (decode c lam n q a) (decode c lam n r b) = true := by
  have hh := (raw_accepts_iff c hc he U V hV q r a b).mp h
  rw [originalBound_eq] at hh
  have hR := originalBound_three_le_registerBits hc2 lam n
  rw [originalBound_eq] at hR
  exact DecisionKernel.program_sound_numbered U V hV hn (fieldBits c lam n)
    (fieldBits_pos c lam n) (fieldBits_odd he lam n) (selectorBits c lam n)
    (selectorBits_le_fieldBits hc lam n) (CanonicalGame.divides c hc lam n) hs
    (four_le_registerBits hc2 lam n) hR (CanonicalGame.selector c hc lam n)
    q.1 r.1 q.2 r.2 a.val b.val hh

/-- Decoding preserves the question law and cannot lower the strategy value. -/
theorem value_le (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    {lam n : ℕ} (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hc2 : 2 ≤ c) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (S : M.ProjStrat (rawGame c hc he U (V.sampler.prog,V.decider.prog) lam n)) :
    S.value ≤ (strategy c hc he U lam n V hs S).value := by
  apply S.value_le_mergeAnswersByQuestion
    (CanonicalGame.quotient c hc he lam n V hs) (decode c lam n) (decode c lam n)
  · intro q r
    rfl
  · exact accepts c hc he U V hV hn hc2 hs

theorem failure_le (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    {lam n : ℕ} (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hc2 : 2 ≤ c) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (S : M.ProjStrat (rawGame c hc he U (V.sampler.prog,V.decider.prog) lam n))
    {ε : ℝ} (hS : 1-S.value ≤ ε) :
    1-(strategy c hc he U lam n V hs S).value ≤ ε :=
  (sub_le_sub_left (value_le c hc he U V hV hn hc2 hs S) 1).trans hS

theorem measurement_supported (c lam n : ℕ) {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] (P : Question c lam n → POVMIn (Verifier.Answers (outerBound c lam n)) R) :
    ∀ W a, ((P (.inl (.pauli W),0)).map (decode c lam n (.inl (.pauli W),0))).op a ≠ 0 →
      ∃ x, a = .pauli (.pauliAns x) := by
  intro W a ha
  by_contra hn
  apply ha
  rw [POVMIn.map_op]
  apply Finset.sum_eq_zero
  intro b hb
  have heq := (Finset.mem_filter.mp hb).2
  exact (hn ⟨_,heq.symm⟩).elim

/-- Full Pauli effects are supported on genuine full Pauli outcomes for Alice. -/
theorem supported_A (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (lam n : ℕ) (V : Verifier 7) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (S : M.ProjStrat (rawGame c hc he U (V.sampler.prog,V.decider.prog) lam n)) :
    ∀ W a, ((strategy c hc he U lam n V hs S).PA (.inl (.pauli W),0)).op a ≠ 0 →
      ∃ x, a = .pauli (.pauliAns x) :=
  measurement_supported c lam n S.PA

/-- Full Pauli effects are supported on genuine full Pauli outcomes for Bob. -/
theorem supported_B (c : ℕ) (hc : 1 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (lam n : ℕ) (V : Verifier 7) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (S : M.ProjStrat (rawGame c hc he U (V.sampler.prog,V.decider.prog) lam n)) :
    ∀ W a, ((strategy c hc he U lam n V hs S).PB (.inl (.pauli W),0)).op a ≠ 0 →
      ∃ x, a = .pauli (.pauliAns x) :=
  measurement_supported c lam n S.PB

end MIPRE.Introspection.CanonicalDecoded

end
end

/- MIPRE.Background.Introspection.CanonicalComplete -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Completeness of the actual compiled introspection verifier

The finite honest PCC strategy supplies prefix, source-output, and Pauli-format
support. Encoding those outcomes preserves perfect play in the executable typed
game. Graph detyping and the zero-index wrapper finish the ambient contract.
-/

noncomputable section
namespace MIPRE.Introspection.CanonicalComplete
open Cost CL CanonicalGame SourceCompiler PauliSamplerParameters DecisionCompiler
open QLD.PauliCL.ExplicitSeed
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

abbrev Answer (c lam n : ℕ) :=
  ParsedAnswer (Fin (registerBits c lam n) → 𝔽₂) (Verifier.Answers ((2^n)^lam))
    (QLD.Answer (field c lam n).carrier (registerPower c lam n) 1)

def encodeAnswer (c : ℕ) (hc : 2 ≤ c) (lam n : ℕ) (a : Answer c lam n) :
    Verifier.Answers (outerBound c lam n) :=
  ⟨DecisionKernel.Answer.bits (field c lam n) a, by
    have hR := originalBound_three_le_registerBits hc lam n
    rw [originalBound_eq] at hR
    simpa only [outerBound,originalBound_eq,registerBits] using DecisionKernel.Answer.bits_length_le_cutoff
      (field c lam n) (registerPower_pos c lam n) (four_le_registerBits hc lam n) hR a⟩

theorem sourceOutput_of_support (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam n : ℕ) (V : Verifier 7)
    (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (S : SyncStrategy (guarded c hc he lam n V hs).doubled)
    (hi : ∀ side w payload y a,
      S.P.M (side,.inr (.introspect,w),payload) (.pair y a) ≠ 0 →
      ∃ x, (AuxiliaryDecision.padded V hs w).eval x = y)
    (q : Bool × CL.Detyping.Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)))
    (a : Answer c lam n) (ha : S.P.M q a ≠ 0) :
    AuxiliaryDecision.sourceOutput (V.sampler.dim (2^n)) q.2.1
      (DecisionKernel.Answer.toRaw (field c lam n) a) := by
  rcases q with ⟨side,t,payload⟩
  rcases t with p | ⟨t,w⟩
  · cases a <;> trivial
  · cases t <;> cases a <;> try trivial
    exact AuxiliaryDecision.sourceOutput_of_attained V hs w _ (hi side w payload _ _ ha)

theorem pauliFormatted_of_support (c : ℕ) (hc : 1 ≤ c) (he : Even c) (lam n : ℕ)
    (V : Verifier 7) (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (S : SyncStrategy (guarded c hc he lam n V hs).doubled)
    (hp : ∀ side t payload a,
      S.P.M (side,.inl t,payload) (.pauli a) ≠ 0 →
      (binaryDecode (permutation c lam n) (basis c he lam n) t payload).fmtOk a = true)
    (q : Bool × CL.Detyping.Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)))
    (a : Answer c lam n) (ha : S.P.M q a ≠ 0) :
    DecisionKernel.Answer.PauliFormatted (fieldBits c lam n) (fieldBits_pos c lam n)
      (fieldBits_odd he lam n) (selectorBits c lam n) _ _ q.2.1 (toBits q.2.2) a := by
  intro t b ht hb
  rcases q with ⟨side,label,payload⟩
  dsimp only at ht
  subst label
  subst a
  convert hp side t payload b ha using 1
  simp only [QLD.PauliBinaryProgram.questionOfBits, ofBits_toBits, binaryDecode,
    permutation, basis, field]
  rfl

theorem encoded_accepts (c : ℕ) (hc : 2 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    {lam n : ℕ} (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hs : V.sampler.dim (2^n) ≤ registerBits c lam n)
    (q r : CL.Detyping.Question DecisionKernel.Label (Fin (PauliSampler.dimension c lam n)))
    (a b : Answer c lam n)
    (ha : DecisionKernel.Answer.PauliFormatted (fieldBits c lam n) (fieldBits_pos c lam n)
      (fieldBits_odd he lam n) (selectorBits c lam n) _ _ q.1 (toBits q.2) a)
    (hb : DecisionKernel.Answer.PauliFormatted (fieldBits c lam n) (fieldBits_pos c lam n)
      (fieldBits_odd he lam n) (selectorBits c lam n) _ _ r.1 (toBits r.2) b)
    (hga : PrefixGuard.holds (AuxiliaryDecision.padded V hs) q.1 a)
    (hgb : PrefixGuard.holds (AuxiliaryDecision.padded V hs) r.1 b)
    (hsa : AuxiliaryDecision.sourceOutput (V.sampler.dim (2^n)) q.1
      (DecisionKernel.Answer.toRaw (field c lam n) a))
    (hsb : AuxiliaryDecision.sourceOutput (V.sampler.dim (2^n)) r.1
      (DecisionKernel.Answer.toRaw (field c lam n) b))
    (h : (quotient c (by omega) he lam n V hs).D q r a b = true) :
    (rawGame c (by omega) he U (V.sampler.prog,V.decider.prog) lam n).D q r
      (encodeAnswer c hc lam n a) (encodeAnswer c hc lam n b) = true := by
  apply (raw_accepts_iff c (by omega) he U V hV q r _ _).mpr
  rw [originalBound_eq]
  have hR := originalBound_three_le_registerBits hc lam n
  rw [originalBound_eq] at hR
  exact DecisionKernel.program_complete_numbered U V hV hn (fieldBits c lam n)
    (fieldBits_pos c lam n) (fieldBits_odd he lam n) (selectorBits c lam n)
    (selectorBits_le_fieldBits (by omega) lam n) (divides c (by omega) lam n) hs
    (four_le_registerBits hc lam n) hR (selector c (by omega) lam n)
    q.1 r.1 q.2 r.2 a b ha hb hga hgb hsa hsb h

/-- The actual typed binary kernel has a perfect PCC strategy whenever the
source verifier does, using the finite honest strategy's support certificates. -/
theorem exists_raw_perfectPCC (c : ℕ) (hc : 2 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    {lam n : ℕ} (V : Verifier 7) (hV : V.IsBounded lam) (hn : 1 ≤ n)
    (hv : V.HasPerfectPCC (2^n) ((2^n)^lam)) :
    ∃ R : SyncStrategy (rawGame c (by omega) he U (V.sampler.prog,V.decider.prog) lam n).doubled,
      R.IsPCC ∧ R.value = 1 := by
  classical
  let hc1 : 1 ≤ c := by omega
  let hs := VerifierSource.dimension_le_registerBits hc V hV hn
  obtain ⟨S,hS,hvS,hg,hi,hp⟩ := exists_perfectPCC c hc1 he lam n V hs hv
  let G := rawGame c hc1 he U (V.sampler.prog,V.decider.prog) lam n
  let f := fun (_ : Bool × CL.Detyping.Question DecisionKernel.Label
    (Fin (PauliSampler.dimension c lam n))) a => encodeAnswer c hc lam n a
  refine ⟨S.mergeAnswersByQuestion G.doubled f,?_,?_⟩
  · exact S.isPCC_mergeAnswersByQuestion G.doubled f (fun _ _ => rfl) hS
  · apply S.perfect_mergeAnswersByQuestion G.doubled f (fun _ _ => rfl) _ hvS
    intro q r a b _ ha hb hd
    have hfa := pauliFormatted_of_support c hc1 he lam n V hs S hp q a ha
    have hfb := pauliFormatted_of_support c hc1 he lam n V hs S hp r b hb
    have hsa := sourceOutput_of_support c hc1 he lam n V hs S hi q a ha
    have hsb := sourceOutput_of_support c hc1 he lam n V hs S hi r b hb
    rw [Game.doubled_D] at hd ⊢
    split_ifs at hd ⊢ with hside
    · have hacc := (PrefixGuard.game_accepts_iff (AuxiliaryDecision.padded V hs)
        Prod.fst (quotient c hc1 he lam n V hs) q.2 r.2 a b).mp hd
      exact encoded_accepts c hc he U V hV hn hs q.2 r.2 a b hfa hfb
        hacc.1 hacc.2.1 hsa hsb hacc.2.2

/-- Completeness for every source index, including the zero-index wrapper. -/
theorem output_hasPerfectPCC (c : ℕ) (hc : 2 ≤ c) (he : Even c) (U : ClockedUniversalMachine)
    (C : ℕ) (hcut : ∀ lam n, cutoffAt c lam n ≤ ansBound C lam n)
    (V : Verifier 7) (lam n : ℕ) (hV : V.IsBounded lam)
    (hv : V.HasPerfectPCC (2^n) ((2^n)^lam)) :
    (DecisionCompiler.output c (by omega) he U (V.sampler.prog,V.decider.prog) lam).HasPerfectPCC n
      (ansBound C lam n) := by
  by_cases hn : n = 0
  · exact hasPerfectPCC_zero c (by omega) he U _ lam n _ (Or.inr hn)
  have hl := hV.two_le
  have hn1 : 1 ≤ n := by omega
  obtain ⟨S,hS,hvS⟩ := exists_raw_perfectPCC c hc he U V hV hn1 hv
  apply output_hasPerfectPCC_of_raw c (by omega) he U _ (by omega) hn1 _ S hS hvS
  simpa only [cutoffAt, show ¬(lam = 0 ∨ n = 0) by omega, ↓reduceIte] using hcut lam n

end MIPRE.Introspection.CanonicalComplete

end
end


