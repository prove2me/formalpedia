-- Prove2me | Definitions.hex_1c.hex_96.Def_NCTBatch214
-- name    : NCTBatch214
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:47:36.89824+00:00
-- url     : https://prove2.me/theorems/1c964c50-7f4a-5d17-9483-0ef67e1489d1
-- title:
--   Support of the honest strategy in the typed quotient
-- statement:
--   The quotient game identifies questions with the same relevant data. On the support of its distribution, the honest prefix and introspection answers satisfy the checks required for completeness.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/HonestIntrospectSupport.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.HonestCompleteGame, MIPRE.Foundations.Introspection.TypedQuotientGame, MIPRE.Foundations.Introspection.AuxiliaryQuotientReindex, MIPRE.Foundations.Introspection.HonestPrefixSupport.

import Definitions.hex_ef.hex_f1.Def_NCTBatch209
import Definitions.hex_44.hex_a4.Def_NCTBatch157
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_7b.hex_30.Def_NCTSof12
import Definitions.hex_8b.hex_91.Def_NCTBatch198
import Definitions.hex_a4.hex_e5.Def_NCTBatch197
import Definitions.hex_1f.hex_92.Def_NCTBatch161

/- MIPRE.Foundations.Introspection.HonestCompleteGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Perfect PCC completeness of the full auxiliary introspection game

The game uses every auxiliary type and the exact induced type graph and parsed
predicate of introspection. Its honest strategy is explicitly constructed on
the seed register tensored with the original strategy. Pauli vertices are not
part of this induced game, and no Pauli-completeness assumption is made.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {F ι A PA P : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype PA] [DecidableEq P] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
  (E : P → P → Bool) (X Z : P) (projectPauli : PA → ι → F)
  (DP : P → P → PA → PA → Bool)

/-- The ordered auxiliary edges of the actual introspection graph. -/
abbrev AuxEdge := {p : AuxQuestion ℓ × AuxQuestion ℓ // TypeGraph.Adj E X Z (.inr p.1) (.inr p.2)}

instance auxEdge_nonempty : Nonempty (AuxEdge (ℓ := ℓ) E X Z) :=
  ⟨⟨((.introspect, false), (.introspect, false)), TypeGraph.adj_self E X Z _⟩⟩

/-- The full induced auxiliary game, retaining all parsed answer constructors. -/
def auxGame : Game (AuxQuestion ℓ) (AuxQuestion ℓ)
    (ParsedAnswer (ι → F) A PA) (ParsedAnswer (ι → F) A PA) :=
  SampledGame.game (fun e : AuxEdge E X Z => e.val.1) (fun e => e.val.2)
    (fun t u => TypedPredicate.check L X Z projectPauli D DP (.inr t) (.inr u))

theorem auxGame_mu_nonadj (t u : AuxQuestion ℓ)
    (hn : ¬ TypeGraph.Adj E X Z (.inr t) (.inr u)) :
    (auxGame L D E X Z projectPauli DP).μ t u = 0 := by
  have he (e : AuxEdge (ℓ := ℓ) E X Z) : (e.val.1, e.val.2) ≠ (t, u) := by
    intro hh
    apply hn
    have h1 : e.val.1 = t := congrArg Prod.fst hh
    have h2 : e.val.2 = u := congrArg Prod.snd hh
    simpa only [h1, h2] using e.property
  simp [auxGame, SampledGame.game, SampledGame.dist, he]

theorem auxGame_mu_pos_adj (t u : AuxQuestion ℓ)
    (h : 0 < (auxGame L D E X Z projectPauli DP).μ t u) :
    TypeGraph.Adj E X Z (.inr t) (.inr u) := by
  by_contra hn
  rw [auxGame_mu_nonadj L D E X Z projectPauli DP t u hn] at h
  exact (lt_irrefl 0) h

variable (R : SyncStrategy (sourceGame L D).doubled)
  (hL : ∀ w, (L w).SupportedOn Finset.univ)

/-- A single actual synchronous strategy covering all auxiliary types at once. -/
def auxStrategy : SyncStrategy (auxGame L D E X Z projectPauli DP).doubled where
  d := Fintype.card ((ι → F) × Fin R.d)
  d_pos := by
    let : Nonempty (Fin R.d) := Fin.pos_iff_nonempty.mp R.d_pos
    exact Fintype.card_pos
  P :=
    { M := fun q a => registerOp (Fintype.equivFin ((ι → F) × Fin R.d)).symm
        (auxOp L D R hL q.2 a)
      selfAdjoint := fun q a => by
        rw [Matrix.star_eq_conjTranspose]
        exact (registerOp_isPVM _ (auxOp_isPVM L D R hL q.2)).isSelfAdjoint a
      projective := fun q a => (registerOp_isPVM _ (auxOp_isPVM L D R hL q.2)).idem a
      normalized := fun q => (registerOp_isPVM _ (auxOp_isPVM L D R hL q.2)).sum_eq_one }

theorem auxStrategy_dimension :
    (auxStrategy L D E X Z projectPauli DP R hL).d = Fintype.card (ι → F) * R.d := by
  simp [auxStrategy, Fintype.card_prod]

theorem doubled_adj (p q : Bool × AuxQuestion ℓ)
    (hμ : 0 < (auxGame L D E X Z projectPauli DP).doubled.μ p q) :
    (p.1 = false ∧ q.1 = true) ∧ TypeGraph.Adj E X Z (.inr p.2) (.inr q.2) := by
  have ht : p.1 = false ∧ q.1 = true := by
    by_contra hn
    simp only [Game.doubled_μ, if_neg hn] at hμ
    exact (lt_irrefl 0) hμ
  refine ⟨ht, auxGame_mu_pos_adj L D E X Z projectPauli DP p.2 q.2 ?_⟩
  simpa only [Game.doubled_μ, if_pos ht] using hμ

set_option backward.isDefEq.respectTransparency false in
theorem auxStrategy_isPCC (hR : R.IsPCC) :
    (auxStrategy L D E X Z projectPauli DP R hL).IsPCC := by
  intro p q hμ a b
  have ha := (doubled_adj L D E X Z projectPauli DP p q hμ).2
  have hh := congrArg (registerOp (Fintype.equivFin ((ι → F) × Fin R.d)).symm)
    (auxOp_commute L D R hL hR E X Z p.2 q.2 ha a b).eq
  simpa only [auxStrategy, registerOp_mul] using hh

set_option backward.isDefEq.respectTransparency false in
theorem auxStrategy_value (hR : R.IsPCC) (hval : R.value = 1) :
    (auxStrategy L D E X Z projectPauli DP R hL).value = 1 := by
  rw [SyncStrategy.value_eq_tracialValue]
  apply tracialValue_eq_one_of_re_eq_zero
  intro p q hμ a b hrej
  obtain ⟨htags, hadj⟩ := doubled_adj L D E X Z projectPauli DP p q hμ
  have hd : TypedPredicate.check L X Z projectPauli D DP (.inr p.2) (.inr q.2) a b = false := by
    change (if p.1 = false ∧ q.1 = true then
      TypedPredicate.check L X Z projectPauli D DP (.inr p.2) (.inr q.2) a b else false) = false at hrej
    simpa only [if_pos htags] using hrej
  have hz : (auxStrategy L D E X Z projectPauli DP R hL).P.M p a *
      (auxStrategy L D E X Z projectPauli DP R hL).P.M q b = 0 := by
    have hh := congrArg (registerOp (Fintype.equivFin ((ι → F) × Fin R.d)).symm)
      (auxOp_reject_zero L D R hL hR hval E X Z projectPauli DP p.2 q.2 hadj a b hd)
    rw [show registerOp (Fintype.equivFin ((ι → F) × Fin R.d)).symm
      (0 : Matrix ((ι → F) × Fin R.d) ((ι → F) × Fin R.d) ℂ) = 0 from rfl] at hh
    simpa only [auxStrategy, registerOp_mul] using hh
  rw [hz, normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

include hL in
/-- Perfect original PCC strategies extend to the full auxiliary introspection game,
with exactly the seed-register dimension increase. -/
theorem exists_auxPerfectPCC (hR : R.IsPCC) (hval : R.value = 1) :
    ∃ Q : SyncStrategy (auxGame L D E X Z projectPauli DP).doubled,
      Q.IsPCC ∧ Q.value = 1 ∧ Q.d = Fintype.card (ι → F) * R.d :=
  ⟨auxStrategy L D E X Z projectPauli DP R hL,
    auxStrategy_isPCC L D E X Z projectPauli DP R hL hR,
    auxStrategy_value L D E X Z projectPauli DP R hL hR hval,
    auxStrategy_dimension L D E X Z projectPauli DP R hL⟩

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.TypedQuotientGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Finite-game transport for quotient hiding checks

The question law is unchanged. Decoding dual answer coordinates gives a
legacy strategy with at least the original value, on the same registers and
state and with every Pauli-question effect unchanged. In the other direction,
copying a legacy strategy preserves perfect PCC completeness and its dimension.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): decoding is question-dependent
answer merging of a projective strategy in any model (`ProjStrat.mergeAnswersByQuestion`), so the
decoded strategy lives in the same model by its type, and the statements about its state and
dimensions have no counterpart. The value comparison `quantumValue_eq` is the tensor-product
instance.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryQuotient
open Classical
open scoped MatrixOrder
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency true

variable {PauliType PauliAnswer F κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Fintype κ] [DecidableEq κ] [Fintype A]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}
  (E : PauliType → PauliType → Bool) (X Z : PauliType)
  (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F (ι) ℓ)
  (project : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
    PauliAnswer → PauliAnswer → Bool)

/-- The complete quotient predicate at actual raw typed questions. -/
def questionCheck (q r : CL.Detyping.Question (QuestionType PauliType ℓ) κ) :
    ParsedAnswer (ι → F) A PauliAnswer → ParsedAnswer (ι → F) A PauliAnswer → Bool :=
  check L X Z project D (fun p s => DP p s q.2 r.2) q.1 r.1

/-- The quotient game retains the full legacy question-pair law. -/
def game : Game (CL.Detyping.Question (QuestionType PauliType ℓ) κ)
    (CL.Detyping.Question (QuestionType PauliType ℓ) κ)
    (ParsedAnswer (ι → F) A PauliAnswer) (ParsedAnswer (ι → F) A PauliAnswer) :=
  TypedPresentation.game E X Z ℓ P (questionCheck X Z L project D DP)

/-- Legacy acceptance implies quotient acceptance on every raw tuple. -/
theorem game_accepts_of_legacy (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (q r : CL.Detyping.Question (QuestionType PauliType ℓ) κ)
    (a b : ParsedAnswer (ι → F) A PauliAnswer)
    (h : (TypedEstimates.parsedGame E X Z P L project D DP).D q r a b = true) :
    (game E X Z P L project D DP).D q r a b = true :=
  check_of_legacy L X Z project D hL _ q.1 r.1 a b h

section Model

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {Ψ : BipartiteModel 𝒞 𝒜 ℬ}

/-- Decode auxiliary answers according to their question's side. -/
abbrev decodedStrategy (S : Ψ.ProjStrat (game E X Z P L project D DP)) :
    Ψ.ProjStrat (TypedEstimates.parsedGame E X Z P L project D DP) :=
  S.mergeAnswersByQuestion _ (fun q => decodeAnswer L q.1) (fun q => decodeAnswer L q.1)

/-- Deterministic answer decoding does not decrease the winning probability. -/
theorem value_le_decodedStrategy (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (S : Ψ.ProjStrat (game E X Z P L project D DP)) :
    S.value ≤ (decodedStrategy E X Z P L project D DP S).value := by
  apply S.value_le_mergeAnswersByQuestion
    (TypedEstimates.parsedGame E X Z P L project D DP)
    (fun q => decodeAnswer L q.1) (fun q => decodeAnswer L q.1) (fun _ _ => rfl)
  intro q r a b h
  exact check_sound L X Z project D hL _ q.1 r.1 a b h

/-- Any failure bound for the quotient strategy also bounds its legacy decoding. -/
theorem decodedStrategy_failure_le (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (S : Ψ.ProjStrat (game E X Z P L project D DP))
    {ε : ℝ} (hS : 1 - S.value ≤ ε) :
    1 - (decodedStrategy E X Z P L project D DP S).value ≤ ε :=
  (sub_le_sub_left (value_le_decodedStrategy E X Z P L project D DP hL S) 1).trans hS

/-- Every Alice effect at every Pauli question is unchanged. -/
theorem decodedStrategy_pauli_A (S : Ψ.ProjStrat (game E X Z P L project D DP))
    (p : PauliType) (x : κ → ZMod 2) (a : ParsedAnswer (ι → F) A PauliAnswer) :
    ((decodedStrategy E X Z P L project D DP S).PA (.inl p, x)).op a =
      (S.PA (.inl p, x)).op a :=
  S.mergeByQuestionPAEq_op _ _ _ _ _ (fun _ => rfl)

/-- Every Bob effect at every Pauli question is unchanged. -/
theorem decodedStrategy_pauli_B (S : Ψ.ProjStrat (game E X Z P L project D DP))
    (p : PauliType) (x : κ → ZMod 2) (a : ParsedAnswer (ι → F) A PauliAnswer) :
    ((decodedStrategy E X Z P L project D DP S).PB (.inl p, x)).op a =
      (S.PB (.inl p, x)).op a :=
  S.mergeByQuestionPBEq_op _ _ _ _ _ (fun _ => rfl)

end Model

variable [DecidableEq A] [DecidableEq PauliAnswer]

/-- Copy the honest synchronous data to the doubled quotient game. -/
abbrev copiedPCC (S : SyncStrategy (TypedEstimates.parsedGame E X Z P L project D DP).doubled) :
    SyncStrategy (game E X Z P L project D DP).doubled := S.copy _

/-- Copying an honest strategy keeps its PCC property. -/
theorem copiedPCC_isPCC
    (S : SyncStrategy (TypedEstimates.parsedGame E X Z P L project D DP).doubled)
    (hS : S.IsPCC) : (copiedPCC E X Z P L project D DP S).IsPCC :=
  SyncStrategy.isPCC_copy hS _ (fun _ _ => rfl)

/-- Every perfect legacy PCC strategy remains perfect in the quotient game. -/
theorem copiedPCC_value_eq_one (hL : ∀ w, (L w).SupportedOn Finset.univ)
    (S : SyncStrategy (TypedEstimates.parsedGame E X Z P L project D DP).doubled)
    (hS : S.value = 1) : (copiedPCC E X Z P L project D DP S).value = 1 := by
  apply S.copy_value_eq_one (game E X Z P L project D DP).doubled (fun _ _ => rfl) _ hS
  intro q r a b h
  simp only [Game.doubled_D] at h ⊢
  split_ifs at h ⊢ with ht
  · exact game_accepts_of_legacy E X Z P L project D DP hL q.2 r.2 a b h

end MIPRE.Introspection.AuxiliaryQuotient

end
end

/- MIPRE.Foundations.Introspection.AuxiliaryQuotientReindex -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Quotient hiding checks commute with coordinate permutations

Only equality of dual quotient classes is transported. The chosen canonical
representatives themselves need not commute with a permutation.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryQuotient
open Finset CL CLChecks AuxiliaryDual Classical
set_option linter.unusedSectionVars false
variable {F ι κ A PA PT : Type*} [Field F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] {ℓ : ℕ}

theorem reindex_eq_iff (e : ι ≃ κ) (x y : ι → F) :
    reindexEquiv e x = reindexEquiv e y ↔ x = y := (reindexEquiv e).injective.eq_iff

theorem dot_reindex (e : ι ≃ κ) (x y : ι → F) :
    (∑ i, reindexEquiv e x i * reindexEquiv e y i) = ∑ i, x i * y i :=
  e.symm.sum_comp (fun i => x i * y i)

/-- Equality of stage-dual outputs is intrinsic, despite their chosen labels. -/
theorem stageDual_reindex_eq_iff (e : ι ≃ κ) (P : CLFun F ι ℓ)
    (k : ℕ) (y x z : ι → F) :
    stageDual (P.reindex e) k (reindexEquiv e y) (reindexEquiv e x) =
      stageDual (P.reindex e) k (reindexEquiv e y) (reindexEquiv e z) ↔
      stageDual P k y x = stageDual P k y z := by
  simp only [stageDual, registerDual_eq_iff_dot]
  simp only [← CL.RegLinear.toLinearMap_apply, stageLinear_toLinearMap,
    CLFun.mapOfPrefix_reindex, CLFun.factorOfPrefix_reindex, LinearMap.comp_apply,
    LinearEquiv.coe_coe, ← map_sub, ← reindexEquiv_proj]
  constructor
  · intro h v hv
    have hh := h (reindexEquiv e v) (by simp only [LinearEquiv.symm_apply_apply, hv, map_zero])
    rwa [dot_reindex] at hh
  · intro h v hv
    obtain ⟨u, rfl⟩ := (reindexEquiv (F := F) e).surjective v
    simp only [LinearEquiv.symm_apply_apply] at hv
    rw [dot_reindex]
    apply h u
    apply (reindexEquiv e).injective
    simpa only [map_zero] using hv

/-- Relabel all binary-register components, retaining ordinary and Pauli answers. -/
def answerEquiv (e : ι ≃ κ) : ParsedAnswer (ι → F) A PA ≃ ParsedAnswer (κ → F) A PA where
  toFun
    | .pauli a => .pauli a
    | .pair y a => .pair (reindexEquiv e y) a
    | .read y yp a => .read (reindexEquiv e y) (reindexEquiv e yp) a
    | .hide y yp x => .hide (reindexEquiv e y) (reindexEquiv e yp) (reindexEquiv e x)
  invFun
    | .pauli a => .pauli a
    | .pair y a => .pair ((reindexEquiv e).symm y) a
    | .read y yp a => .read ((reindexEquiv e).symm y) ((reindexEquiv e).symm yp) a
    | .hide y yp x => .hide ((reindexEquiv e).symm y) ((reindexEquiv e).symm yp)
        ((reindexEquiv e).symm x)
  left_inv a := by cases a <;> simp
  right_inv a := by cases a <;> simp

@[simp] theorem fits_answerEquiv (e : ι ≃ κ) (t : QuestionType PT ℓ)
    (a : ParsedAnswer (ι → F) A PA) :
    TypedPredicate.fits t (answerEquiv e a) = TypedPredicate.fits t a := by
  rcases t with p | ⟨t,w⟩
  · cases a <;> rfl
  · cases t <;> cases a <;> rfl

theorem hidingNext_reindex (e : ι ≃ κ) (P : CLFun F ι ℓ) (k : ℕ)
    (y yp x z zp v : ι → F) :
    hidingNext (P.reindex e) k
      (reindexEquiv e y, reindexEquiv e yp, reindexEquiv e x)
      (reindexEquiv e z, reindexEquiv e zp, reindexEquiv e v) ↔
      hidingNext P k (y, yp, x) (z, zp, v) := by
  simp only [hidingNext, outputPrefix_reindex, prefixRegister_reindex,
    ← CLChecks.map_compl, ← reindexEquiv_proj, reindex_eq_iff,
    stageDual_reindex_eq_iff]

theorem hidingPauli_reindex (e : ι ≃ κ) (P : CLFun F ι ℓ)
    (x y yp z : ι → F) :
    hidingPauli (P.reindex e) (reindexEquiv e x)
      (reindexEquiv e y, reindexEquiv e yp, reindexEquiv e z) ↔
      hidingPauli P x (y, yp, z) := by
  unfold hidingPauli
  rw [← map_zero (reindexEquiv (F := F) e), stageDual_reindex_eq_iff,
    CLFun.factorOfPrefix_reindex, ← CLChecks.map_compl, ← reindexEquiv_proj,
    ← reindexEquiv_proj, reindex_eq_iff]

theorem hidingRead_reindex (e : ι ≃ κ) (P : CLFun F ι ℓ)
    (y yp x z zp : ι → F) (a : A) :
    CLChecks.hidingRead (P.reindex e)
      (reindexEquiv e y, reindexEquiv e yp, reindexEquiv e x)
      (reindexEquiv e z, reindexEquiv e zp, a) ↔
      CLChecks.hidingRead P (y, yp, x) (z, zp, a) := by
  simp only [CLChecks.hidingRead, outputPrefix_reindex, reindex_eq_iff]

variable (e : ι ≃ κ) (L : Bool → CLFun F ι ℓ) (X Z : PT)
  (project : PA → ι → F) (D : (ι → F) → (ι → F) → A → A → Bool)

set_option backward.isDefEq.respectTransparency false in
theorem directed_reindex (t u : QuestionType PT ℓ)
    (a b : ParsedAnswer (ι → F) A PA) :
    directed (fun w => (L w).reindex e) X Z (fun a => reindexEquiv e (project a))
      (fun x y => D ((reindexEquiv e).symm x) ((reindexEquiv e).symm y))
      t u (answerEquiv e a) (answerEquiv e b) = directed L X Z project D t u a b := by
  fun_cases directed L X Z project D t u a b <;>
    simp_all only [directed, answerEquiv, Equiv.coe_fn_mk, CLChecks.sampling,
      CLFun.eval_reindex, CLChecks.reading, hidingRead_reindex, hidingNext_reindex,
      hidingPauli_reindex, reindex_eq_iff, LinearEquiv.symm_apply_apply,
      and_self, ↓reduceIte] <;> try rfl
  case case3 => exact decide_eq_decide.mpr Iff.rfl
  case case5 => exact decide_eq_decide.mpr Iff.rfl
  case case14 =>
    split <;> try rfl
    all_goals cases a <;> cases b <;> simp_all [-Bool.forall_bool]
    all_goals
      rename_i hbad
      exfalso
      apply hbad <;> rfl

theorem check_reindex (DP : PT → PT → PA → PA → Bool)
    (t u : QuestionType PT ℓ) (a b : ParsedAnswer (ι → F) A PA) :
    check (fun w => (L w).reindex e) X Z (fun a => reindexEquiv e (project a))
      (fun x y => D ((reindexEquiv e).symm x) ((reindexEquiv e).symm y))
      DP t u (answerEquiv e a) (answerEquiv e b) = check L X Z project D DP t u a b := by
  simp only [check, fits_answerEquiv, Equiv.apply_eq_iff_eq, directed_reindex]
  cases t <;> cases u <;> cases a <;> cases b <;> rfl

end MIPRE.Introspection.AuxiliaryQuotient
end

end

/- MIPRE.Foundations.Introspection.HonestPrefixSupport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Attained prefixes of honest hiding and reading outcomes

The honest register matrices already vanish outside the image of the relevant
CL computation. These lemmas expose that support on whole operators and on the
complete parsed-answer alphabet, so executable prefix scans may reject unattained
claims without changing honest measurements.
-/

noncomputable section
namespace MIPRE.Introspection.Honest

open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- A nonzero honest Hide outcome reports an actual output after exactly `k` stages. -/
theorem hideOp_output_attained (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (a : HideLabel F ι) (ha : hideOp P k h a ≠ 0) :
    ∃ x, (P.truncate k).eval x = a.1 := by
  by_contra hn
  apply ha
  ext x x'
  by_contra he
  exact hn ⟨x, hideOp_entry_prefix P k h a x x' he⟩

/-- Every earlier prefix of a nonzero honest Hide claim is attained by the same seed. -/
theorem hideOp_prefix_attained (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (a : HideLabel F ι) (ha : hideOp P k h a ≠ 0)
    (j : ℕ) (hj : j ≤ k) : ∃ x, (P.truncate j).eval x = P.outputPrefix j a.1 := by
  obtain ⟨x, hx⟩ := hideOp_output_attained P k h a ha
  refine ⟨x, ?_⟩
  rw [← hx, ← h.outputPrefix_eval k, CLChecks.outputPrefix_outputPrefix h _ hj,
    h.outputPrefix_eval]

/-- A nonzero honest Read outcome reports an actual complete CL output. -/
theorem readOp_output_attained (P : CL.CLFun F ι ℓ)
    (h : P.SupportedOn univ) (a : ReadLabel F ι) (ha : readOp P h a ≠ 0) :
    ∃ x, P.eval x = a.1 := by
  by_contra hn
  apply ha
  ext x x'
  by_contra he
  have hx := readRegister_entry_nonzero P univ h a
    (univRestriction x) (univRestriction x') he
  exact hn ⟨x, by simpa using hx⟩

/-- Every prefix of a nonzero honest Read claim is attained, including `ℓ - 1`. -/
theorem readOp_prefix_attained (P : CL.CLFun F ι ℓ)
    (h : P.SupportedOn univ) (a : ReadLabel F ι) (ha : readOp P h a ≠ 0)
    (j : ℕ) : ∃ x, (P.truncate j).eval x = P.outputPrefix j a.1 := by
  obtain ⟨x, hx⟩ := readOp_output_attained P h a ha
  exact ⟨x, by rw [← hx, h.outputPrefix_eval]⟩

variable {A PA : Type*} [Fintype A] [DecidableEq A] [Fintype PA]
  (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
  (R : SyncStrategy (sourceGame L D).doubled)

/-- Tensoring with the source identity does not create unattained Hide labels. -/
theorem parsedHideOp_prefix_attained (w : Bool) (k : ℕ) (h : (L w).SupportedOn univ)
    (y yp z : ι → F)
    (ha : parsedHideOp (PA := PA) L D R w k h (.hide y yp z) ≠ 0)
    (j : ℕ) (hj : j ≤ k) :
    ∃ x, ((L w).truncate j).eval x = (L w).outputPrefix j y := by
  apply hideOp_prefix_attained (L w) k h (y, yp, z) _ j hj
  intro hz
  apply ha
  simp [parsedHideOp, hz]

/-- Tensoring with the source answer effect does not create unattained Read labels. -/
theorem parsedReadOp_prefix_attained (w : Bool) (h : (L w).SupportedOn univ)
    (y yp : ι → F) (a : A)
    (ha : parsedReadOp (PA := PA) L D R w h (.read y yp a) ≠ 0) (j : ℕ) :
    ∃ x, ((L w).truncate j).eval x = (L w).outputPrefix j y := by
  apply readOp_prefix_attained (L w) h (y, yp) _ j
  intro hz
  apply ha
  simp [parsedReadOp, fullReadOp, hz]

/-- Every nonzero honest auxiliary effect passes the local prefix guard. The
claim includes every parsed label, so no format promise is needed. -/
theorem auxOp_nonzero_prefixGuard {P : Type*}
    (hL : ∀ w, (L w).SupportedOn univ) (t : AuxQuestion ℓ)
    (a : ParsedAnswer (ι → F) A PA) (ha : auxOp L D R hL t a ≠ 0) :
    PrefixGuard.holds L (.inr t : QuestionType P ℓ) a := by
  rcases t with ⟨t, w⟩
  cases t <;> cases a <;> try trivial
  · exact parsedReadOp_prefix_attained (PA := PA) L D R w (hL w) _ _ _ ha (ℓ - 1)
  · exact parsedHideOp_prefix_attained (PA := PA) L D R w _ (hL w) _ _ _ ha _ le_rfl

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HonestIntrospectSupport -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Attained outputs of honest Introspect measurements

The honest Introspect readout has zero effect on every claimed question outside
the source computation's image. This support statement needs no assumption on
the source strategy's value or commutation.
-/

noncomputable section
namespace MIPRE.Introspection.Honest

open Finset Matrix Classical
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι A PA : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι]
  [Fintype A] [DecidableEq A] [Fintype PA] {ℓ : ℕ}
  (L : Bool → CL.CLFun F ι ℓ) (D : (ι → F) → (ι → F) → A → A → Bool)
  (R : SyncStrategy (sourceGame L D).doubled)

theorem coreOp_eq_zero_of_unattained (t : CoreType) (y : ι → F) (a : A)
    (hy : ¬ ∃ x, displayed L t x = y) : coreOp L D R t (y,a) = 0 := by
  have hz : readout (displayed L t) y = 0 := by
    ext x x'
    have hn : displayed L t x ≠ y := fun h => hy ⟨x,h⟩
    simp [readout, Matrix.diagonal_apply, hn]
  simp [coreOp, kronReadout, hz]

theorem coreOp_displayed_attained (t : CoreType) (y : ι → F) (a : A)
    (ha : coreOp L D R t (y,a) ≠ 0) : ∃ x, displayed L t x = y := by
  by_contra hn
  exact ha (coreOp_eq_zero_of_unattained L D R t y a hn)

/-- A nonzero honest Introspect answer reports an actual full source output. -/
theorem introspectOp_output_attained (w : Bool) (y : ι → F) (a : A)
    (ha : coreOp L D R (false,w) (y,a) ≠ 0) : ∃ x, (L w).eval x = y :=
  coreOp_displayed_attained L D R (false,w) y a ha

theorem parsedIntrospectOp_output_attained (w : Bool) (y : ι → F) (a : A)
    (ha : parsedCoreOp (PA := PA) L D R (false,w) (.pair y a) ≠ 0) :
    ∃ x, (L w).eval x = y := introspectOp_output_attained L D R w y a ha

theorem auxOp_introspect_output_attained (hL : ∀ w, (L w).SupportedOn univ)
    (w : Bool) (y : ι → F) (a : A)
    (ha : auxOp (PA := PA) L D R hL (.introspect,w) (.pair y a) ≠ 0) :
    ∃ x, (L w).eval x = y := parsedIntrospectOp_output_attained (PA := PA) L D R w y a ha

end MIPRE.Introspection.Honest

end
end


