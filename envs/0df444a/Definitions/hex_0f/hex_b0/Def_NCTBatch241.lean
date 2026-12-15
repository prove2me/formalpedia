-- Prove2me | Definitions.hex_0f.hex_b0.Def_NCTBatch241
-- name    : NCTBatch241
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:55:00.856356+00:00
-- url     : https://prove2.me/theorems/0fb04db9-a1e8-5751-bc15-a007c4ad678d
-- title:
--   Two-sided adaptive extraction
-- statement:
--   Exchanging the players gives the second iteration of the adaptive argument. The terminal estimates transfer the decoded measurements and state to a strategy satisfying the soundness bounds.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/ValidPauliSoundness.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.AdaptivePlayerSwap, MIPRE.Foundations.Introspection.AdaptiveTerminalInvariant, MIPRE.Foundations.Introspection.AdaptiveBobIteration, MIPRE.Foundations.Introspection.TerminalOptionExtraction, MIPRE.Foundations.Introspection.AdaptiveTwoSidedIteration.

import Definitions.hex_e2.hex_95.Def_NCTBatch237
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_c0.hex_92.Def_NCTBatch174
import Definitions.hex_a0.hex_b5.Def_NCTBatch225
import Definitions.hex_17.hex_60.Def_NCTBatch032
import Definitions.hex_d5.hex_17.Def_NCTBatch231
import Definitions.hex_44.hex_a4.Def_NCTBatch157
import Definitions.hex_bc.hex_5f.Def_NCTBatch145
import Definitions.hex_49.hex_bf.Def_NCTBatch176

/- MIPRE.Foundations.Introspection.AdaptivePlayerSwap -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exchanging players in the actual parsed introspection game

The Pauli predicate is transposed explicitly; no symmetry of that predicate
is assumed. The directed auxiliary checks already include both orientations,
so the original decision predicate and role-indexed CL maps stay unchanged.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): exchanging the players is the
swapped model `Ξ.swap`, whose register model is the swapped register model
(`BipartiteModel.regSwap`, with both homomorphisms the identity), so the value, the primitive Z
errors and the hiding errors move between the two players with no loss.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

/-- A uniform seed involution exchanging the question maps gives a symmetric law. -/
theorem sampled_dist_swap_of_equiv {S Q : Type*} [Fintype S] [Fintype Q]
    (qA qB : S → Q) (e : S ≃ S)
    (hA : ∀ s, qA (e s) = qB s) (hB : ∀ s, qB (e s) = qA s) (x y : Q) :
    SampledGame.dist qA qB x y = SampledGame.dist qA qB y x := by
  unfold SampledGame.dist
  congr 1
  calc
    (∑ s, if (qA s, qB s) = (x, y) then (1 : ℝ) else 0) =
        ∑ s, if (qA (e s), qB (e s)) = (y, x) then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      rw [hA, hB]
      simp only [Prod.mk.injEq, and_comm]
    _ = _ := e.sum_comp (fun s => if (qA s, qB s) = (y, x) then (1 : ℝ) else 0)

namespace TypedPresentation

variable {PauliType κ A B : Type*} [Fintype PauliType] [DecidableEq PauliType]
  [Fintype κ] [DecidableEq κ] [Fintype A] [Fintype B]

/-- The exact involution of the uniformly sampled ordered type edges. -/
def edgeSwap (E : PauliType → PauliType → Bool) (X Z : PauliType) (ℓ : ℕ) :
    CL.Detyping.Edge (TypeGraph.Adj (ℓ := ℓ) E X Z) ≃
      CL.Detyping.Edge (TypeGraph.Adj (ℓ := ℓ) E X Z) where
  toFun e := ⟨e.val.swap, by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    exact TypeGraph.symmetric E X Z _ _ (mem_filter.mp e.property).2⟩
  invFun e := ⟨e.val.swap, by
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    exact TypeGraph.symmetric E X Z _ _ (mem_filter.mp e.property).2⟩
  left_inv e := by apply Subtype.ext; rfl
  right_inv e := by apply Subtype.ext; rfl

/-- Reversing the ordered edge and retaining the common seed exchanges the
two questions, for arbitrary Pauli samplers. -/
theorem mu_swap (E : PauliType → PauliType → Bool) (X Z : PauliType) (ℓ : ℕ)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3)
    (D D' : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      CL.Detyping.Question (QuestionType PauliType ℓ) κ → A → B → Bool)
    (x y : CL.Detyping.Question (QuestionType PauliType ℓ) κ) :
    (game E X Z ℓ P D').μ x y = (game E X Z ℓ P D).μ y x := by
  change SampledGame.dist (CL.Detyping.typedQuestion
      (E := TypeGraph.Adj (ℓ := ℓ) E X Z) (fun _ => family P) false)
      (CL.Detyping.typedQuestion (fun _ => family P) true) x y =
    SampledGame.dist (CL.Detyping.typedQuestion
      (E := TypeGraph.Adj (ℓ := ℓ) E X Z) (fun _ => family P) false)
      (CL.Detyping.typedQuestion (fun _ => family P) true) y x
  let e := (edgeSwap E X Z ℓ).prodCongr (Equiv.refl (κ → ZMod 2))
  exact sampled_dist_swap_of_equiv _ _ e (fun _ => rfl) (fun _ => rfl) x y

end TypedPresentation

namespace TypedEstimates

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] {ℓ : ℕ}

/-- Transpose every Pauli input, including the actual question contents. -/
def transposePauliPredicate
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool) :=
  fun p q x y a b => DP q p y x b a

theorem transposePauliPredicate_transpose
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool) :
    transposePauliPredicate (transposePauliPredicate DP) = DP := rfl

set_option backward.isDefEq.respectTransparency false in
theorem questionCheck_transpose (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (q r : CL.Detyping.Question (QuestionType PauliType ℓ) κ)
    (a b : ParsedAnswer (ι → F) A PauliAnswer) :
    questionCheck L X Z projectPauli D (transposePauliPredicate DP) q r a b =
      questionCheck L X Z projectPauli D DP r q b a := by
  apply Bool.eq_iff_iff.mpr
  simp only [questionCheck, TypedPredicate.check, Bool.and_eq_true]
  constructor
  all_goals
    rintro ⟨⟨⟨⟨⟨ht, hu⟩, hc⟩, hp⟩, hd⟩, hr⟩
    refine ⟨⟨⟨⟨⟨hu, ht⟩, ?_⟩, ?_⟩, hr⟩, hd⟩
    · by_cases h : q.1 = r.1
      · simp only [if_pos h, if_pos h.symm, decide_eq_true_eq] at hc ⊢
        exact hc.symm
      · simp only [if_neg h, if_neg (Ne.symm h)]
    · clear ht hu hc hd hr
      rcases q with ⟨q, x⟩
      rcases r with ⟨r, y⟩
      cases q <;> cases r <;> cases a <;> cases b <;> exact hp

/-- Transposing the Pauli predicate exchanges the players of the parsed game. -/
theorem parsedGame_transpose (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool) :
    parsedGame E X Z P L projectPauli D (transposePauliPredicate DP) =
      (parsedGame E X Z P L projectPauli D DP).swap := by
  have hμ : (parsedGame E X Z P L projectPauli D (transposePauliPredicate DP)).μ =
      (parsedGame E X Z P L projectPauli D DP).swap.μ :=
    funext fun x => funext fun y => TypedPresentation.mu_swap E X Z ℓ P
      (questionCheck L X Z projectPauli D DP)
      (questionCheck L X Z projectPauli D (transposePauliPredicate DP)) x y
  have hD : (parsedGame E X Z P L projectPauli D (transposePauliPredicate DP)).D =
      (parsedGame E X Z P L projectPauli D DP).swap.D :=
    funext fun x => funext fun y => funext fun a => funext fun b =>
      questionCheck_transpose L X Z projectPauli D DP x y a b
  generalize parsedGame E X Z P L projectPauli D (transposePauliPredicate DP) = G at hμ hD
  cases G
  cases hμ
  cases hD
  rfl

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ]
  [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ] (Ξ : BipartiteModel 𝒞 𝒜 ℬ)
variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The register model of the swapped model is the swapped register model: Born probabilities
agree, along `regSwap`. -/
theorem swap_reg_bornProb (Y : Matrix I I ℬ) (X : Matrix I I 𝒜) :
    (Ξ.swap.reg I).bornProb Y X = (Ξ.reg I).swap.bornProb Y X :=
  BipartiteModel.LocalIsometry.bornProb_of_W_ψ Ξ.regSwap_W_ψ Y X

theorem swap_reg_povmValue {X' Y' A' B' : Type*} [Fintype X'] [Fintype Y'] [Fintype A']
    [Fintype B'] (G : Game X' Y' A' B') (PA : X' → POVMIn A' (Matrix I I ℬ))
    (PB : Y' → POVMIn B' (Matrix I I 𝒜)) :
    (Ξ.swap.reg I).povmValue G PA PB = (Ξ.reg I).swap.povmValue G PA PB := by
  unfold BipartiteModel.povmValue BipartiteModel.condWin
  simp only [swap_reg_bornProb]

theorem swap_reg_stateSqNorm (Y : Matrix I I ℬ) :
    (Ξ.swap.reg I).stateSqNorm Y = (Ξ.reg I).swap.stateSqNorm Y :=
  BipartiteModel.LocalIsometry.stateSqNorm_of_W_ψ Ξ.regSwap_W_ψ Y

theorem swap_reg_swap_stateSqNorm (X : Matrix I I 𝒜) :
    (Ξ.swap.reg I).swap.stateSqNorm X = (Ξ.reg I).stateSqNorm X :=
  BipartiteModel.LocalIsometry.swap_stateSqNorm_of_W_ψ Ξ.regSwap_W_ψ X

theorem swap_reg_xSqNorm (Y : Matrix I I ℬ) (X : Matrix I I 𝒜) :
    (Ξ.swap.reg I).xSqNorm Y X = (Ξ.reg I).xSqNorm X Y :=
  (BipartiteModel.LocalIsometry.xSqNorm_of_W_ψ Ξ.regSwap_W_ψ Y X).trans ((Ξ.reg I).xSqNorm_swap X Y)

/-- The original game's value is preserved by exchanging players and
transposing only the supplied Pauli predicate. -/
theorem parsedGame_value_swap (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) :
    (Ξ.swap.reg (ι → F)).povmValue
        (parsedGame E X Z P L projectPauli D (transposePauliPredicate DP)) MB MA =
      (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB := by
  rw [swap_reg_povmValue, parsedGame_transpose, BipartiteModel.povmValue_swap_game]

theorem introBobZError_swap (projectPauli : PauliAnswer → ι → F)
    (Z : PauliType) (q : κ → ZMod 2)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) :
    introBobZError projectPauli Z q Ξ.swap MA = introAliceZError projectPauli Z q Ξ MA :=
  Finset.sum_congr rfl fun _ _ => swap_reg_swap_stateSqNorm Ξ _

theorem introAliceZError_swap (projectPauli : PauliAnswer → ι → F)
    (Z : PauliType) (q : κ → ZMod 2)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) :
    introAliceZError projectPauli Z q Ξ.swap MB = introBobZError projectPauli Z q Ξ MB :=
  Finset.sum_congr rfl fun _ _ => swap_reg_stateSqNorm Ξ _

theorem hidingAliceError_swap (L : Bool → CL.CLFun F ι ℓ) (w : Bool)
    (hL : (L w).SupportedOn univ)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ)) (j : Fin ℓ) :
    hidingAliceError L w hL Ξ.swap MB j = hidingBobError L w hL Ξ MB j :=
  Finset.sum_congr rfl fun _ _ => swap_reg_xSqNorm Ξ _ _

theorem hidingBobError_swap (L : Bool → CL.CLFun F ι ℓ) (w : Bool)
    (hL : (L w).SupportedOn univ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)) (j : Fin ℓ) :
    hidingBobError L w hL Ξ.swap MA j = hidingAliceError L w hL Ξ MA j :=
  Finset.sum_congr rfl fun _ _ => swap_reg_xSqNorm Ξ _ _

end TypedEstimates
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptiveTerminalInvariant -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Terminal adaptive invariants are conditional readouts

An exact CL presentation has no remaining coordinates at its final level.
The terminal residual measurements therefore act on the auxiliary register
alone. Valid answers have exactly the claimed question readout; the
malformed outcome remains an explicit sum of conditional auxiliary effects.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): a terminal residual operator
is a block matrix over the empty remaining register with entries in the first player's algebra
`𝒜` of the auxiliary model, so it is its single entry, at the unique (zero) vector. That
identification is a unital `⋆`-algebra isomorphism onto `𝒜` (`terminalResidualEquiv`), which
replaces the basis reindexing inserting the unique empty-register vector; the auxiliary
measurement `terminalAuxPOVM` is a POVM in `𝒜`, pushed forward along it; and the question readout
tensored with an auxiliary effect `X` is `smulKron X (readout P.eval y)`, the `conditionalReadout`
of `FinalExtraction.lean`, whose `extractedStrategy` takes such auxiliary families in `𝒜`.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {F ι A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Fintype ι] [DecidableEq ι]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜]

theorem stageRemaining_terminal {P : CL.CLFun F ι ℓ}
    (hP : P.ExactlyOn univ) (y : ι → F) : stageRemaining P ℓ y = ∅ := by
  simp only [stageRemaining, CLChecks.prefixRegister_full hP, Finset.compl_univ]

/-- Every vector on the empty remaining register is its zero vector. -/
theorem terminalRemaining_eq_zero {P : CL.CLFun F ι ℓ}
    (hP : P.ExactlyOn univ) (y : ι → F) (u : stageRemaining P ℓ y → F) : u = 0 := by
  funext i
  have hi : i.val ∈ (∅ : Finset ι) := by
    simpa only [stageRemaining_terminal hP] using i.property
  simp at hi

/-- The terminal residual algebra is the auxiliary algebra: a block matrix over the empty
remaining register is its entry at the unique empty-register vector. -/
def terminalResidualEquiv {P : CL.CLFun F ι ℓ}
    (hP : P.ExactlyOn univ) (y : ι → F) :
    Matrix (stageRemaining P ℓ y → F) (stageRemaining P ℓ y → F) 𝒜 ≃⋆ₐ[ℂ] 𝒜 where
  toFun M := M 0 0
  invFun X := Matrix.of fun _ _ => X
  left_inv M := by
    ext u u'
    rw [terminalRemaining_eq_zero hP y u, terminalRemaining_eq_zero hP y u']
    rfl
  right_inv _ := rfl
  map_mul' M M' := by
    change (M * M') 0 0 = M 0 0 * M' 0 0
    rw [Matrix.mul_apply]
    exact Finset.sum_eq_single 0 (fun u _ hu => absurd (terminalRemaining_eq_zero hP y u) hu)
      fun h => absurd (mem_univ _) h
  map_add' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem terminalResidualEquiv_apply {P : CL.CLFun F ι ℓ}
    (hP : P.ExactlyOn univ) (y : ι → F)
    (M : Matrix (stageRemaining P ℓ y → F) (stageRemaining P ℓ y → F) 𝒜) :
    terminalResidualEquiv hP y M = M 0 0 := rfl

/-- Reassembling a terminal residual operator is exactly a question readout
tensored with its single entry, an operator of the auxiliary algebra. -/
theorem prefixResidualOp_terminal {P : CL.CLFun F ι ℓ}
    (hP : P.ExactlyOn univ) (y : ι → F)
    (M : Matrix (stageRemaining P ℓ y → F) (stageRemaining P ℓ y → F) 𝒜) :
    prefixResidualOp P ℓ y M = smulKron (terminalResidualEquiv hP y M) (readout P.eval y) := by
  have he (x x' : ι → F) :
      (∀ i ∈ CLChecks.prefixRegister P ℓ y, x i = x' i) ↔ x = x' := by
    rw [CLChecks.prefixRegister_full hP y]
    exact ⟨fun h => funext fun i => h i (mem_univ i), fun h i _ => h ▸ rfl⟩
  ext x x'
  rw [prefixResidualOp_apply P hP.supportedOn, smulKron_apply, terminalResidualEquiv_apply,
    terminalRemaining_eq_zero hP y (fun i => x i), terminalRemaining_eq_zero hP y (fun i => x' i)]
  simp only [readout, Matrix.diagonal_apply, he, CL.CLFun.truncate_self]
  by_cases hx : x = x' <;> by_cases hy : P.eval x = y <;> simp [hx, hy]

/-- Forget only the question component of a valid answer. Malformed answers
remain malformed. -/
def terminalAnswerMap : Option ((ι → F) × A) → Option A := Option.map Prod.snd

section Measurement

variable [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
variable {P : CL.CLFun F ι ℓ}
  {N : POVMIn (Option ((ι → F) × A)) (Matrix (ι → F) (ι → F) 𝒜)}

theorem IntroPrefixInvariant.terminal_residual_some_zero
    (I : IntroPrefixInvariant P ℓ N) (hP : P.ExactlyOn univ)
    (y x : ι → F) (a : A) (hxy : x ≠ y) :
    (I.residual y).op (some (x, a)) = 0 :=
  I.support y x a (by simpa only [hP.outputPrefix_univ x] using hxy)

/-- Coarsening a terminal branch loses no valid-answer effect: its question
component was already fixed by the structural support invariant. -/
theorem IntroPrefixInvariant.terminal_map_some
    (I : IntroPrefixInvariant P ℓ N) (hP : P.ExactlyOn univ)
    (y : ι → F) (a : A) :
    ((I.residual y).map terminalAnswerMap).op (some a) = (I.residual y).op (some (y, a)) := by
  rw [POVMIn.map_op]
  apply Finset.sum_eq_single (some (y, a))
  · intro b hb hba
    have he : terminalAnswerMap b = some a := (mem_filter.mp hb).2
    cases b with
    | none => cases he
    | some b =>
      have hsecond : b.2 = a := Option.some.inj he
      have hfirst : b.1 ≠ y := by
        intro h
        exact hba (congrArg some (Prod.ext h hsecond))
      exact I.terminal_residual_some_zero hP y b.1 b.2 hfirst
  · intro h
    exact False.elim (h (by simp [terminalAnswerMap]))

theorem IntroPrefixInvariant.terminal_map_none
    (I : IntroPrefixInvariant P ℓ N) (y : ι → F) :
    ((I.residual y).map terminalAnswerMap).op none = (I.residual y).op none := by
  rw [POVMIn.map_op]
  apply Finset.sum_eq_single none
  · intro b hb hbnone
    have he : terminalAnswerMap b = none := (mem_filter.mp hb).2
    cases b with
    | none => exact False.elim (hbnone rfl)
    | some b => cases he
  · intro h
    exact False.elim (h (by simp [terminalAnswerMap]))

/-- The actual auxiliary measurement extracted from the terminal invariant, in the first player's
algebra of the auxiliary model. It is normalized on `Option A`, including the malformed outcome. -/
def terminalAuxPOVM (hP : P.ExactlyOn univ)
    (I : IntroPrefixInvariant P ℓ N) (y : ι → F) : POVMIn (Option A) 𝒜 :=
  ((I.residual y).map terminalAnswerMap).pushforward
    (terminalResidualEquiv (𝒜 := 𝒜) hP y).toNonUnitalStarAlgHom
    (((terminalResidualEquiv (𝒜 := 𝒜) hP y).toNonUnitalStarAlgHom_apply 1).trans (map_one _))

theorem terminalAuxPOVM_isPVM (hP : P.ExactlyOn univ)
    (I : IntroPrefixInvariant P ℓ N) (y : ι → F) :
    IsPVMIn (terminalAuxPOVM hP I y).op :=
  POVMIn.isPVMIn_pushforward _ _ (POVMIn.isPVMIn_map (I.projective y) terminalAnswerMap)

theorem terminalAuxPOVM_some (hP : P.ExactlyOn univ)
    (I : IntroPrefixInvariant P ℓ N) (y : ι → F) (a : A) :
    (terminalAuxPOVM hP I y).op (some a) =
      terminalResidualEquiv hP y ((I.residual y).op (some (y, a))) := by
  rw [terminalAuxPOVM, POVMIn.pushforward_op, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    I.terminal_map_some hP]

theorem terminalAuxPOVM_none (hP : P.ExactlyOn univ)
    (I : IntroPrefixInvariant P ℓ N) (y : ι → F) :
    (terminalAuxPOVM hP I y).op none = terminalResidualEquiv hP y ((I.residual y).op none) := by
  rw [terminalAuxPOVM, POVMIn.pushforward_op, StarAlgEquiv.toNonUnitalStarAlgHom_apply,
    I.terminal_map_none]

/-- Every valid terminal answer is an exact conditional readout of the
question, with the concrete auxiliary PVM constructed above. -/
theorem IntroPrefixInvariant.terminal_some
    (I : IntroPrefixInvariant P ℓ N) (hP : P.ExactlyOn univ)
    (y : ι → F) (a : A) :
    N.op (some (y, a)) = smulKron ((terminalAuxPOVM hP I y).op (some a)) (readout P.eval y) := by
  rw [I.form]
  have hs : (∑ x, prefixResidualOp P ℓ x ((I.residual x).op (some (y, a)))) =
      prefixResidualOp P ℓ y ((I.residual y).op (some (y, a))) := by
    apply Finset.sum_eq_single y
    · intro x _ hxy
      rw [I.terminal_residual_some_zero hP x y a (Ne.symm hxy), prefixResidualOp,
        smulKron_zero_left, map_zero]
    · intro h
      exact False.elim (h (mem_univ y))
  rw [hs, prefixResidualOp_terminal hP, terminalAuxPOVM_some]

/-- Malformed answers are retained as the sum of their conditional
auxiliary effects. No zero-malformed-mass assumption is used. -/
theorem IntroPrefixInvariant.terminal_none
    (I : IntroPrefixInvariant P ℓ N) (hP : P.ExactlyOn univ) :
    N.op none = ∑ y, smulKron ((terminalAuxPOVM hP I y).op none) (readout P.eval y) := by
  rw [I.form]
  apply Finset.sum_congr rfl
  intro y _
  rw [prefixResidualOp_terminal hP, terminalAuxPOVM_none]

end Measurement

end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptiveBobIteration -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Actual Bob iteration and the error transport between the two blocks

The checked Alice construction is applied with the players exchanged and
the Pauli predicate transposed. Returning to the original player order leaves
Alice's entire measurement family literally unchanged. The additional local
registers belong only to Bob's side.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the Alice iteration runs on the
swapped model `Ξ.swap`, and returns a model `N` over the first player's algebra; the Bob-extended
model is `N.Ξ.swap`, and it reduces to `Ξ` because `N.Ξ` reduces to `Ξ.swap`
(`BipartiteModel.POVMReduces.swap`). Every error of the two players moves across the exchange with
no loss (`AdaptivePlayerSwap`), so the matrix version's explicit Bob state and its transport lemmas
have no counterpart.
-/

noncomputable section
namespace MIPRE.Introspection.TypedEstimates
open Finset Matrix Classical
set_option linter.unusedSectionVars false

universe u v

variable {PauliType PauliAnswer κ : Type*} {F ι A : Type}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type u} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
  [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]

/-- The actual finite Bob induction in the original game and player order.
Alice's full measurement family is retained, so any previously completed
Alice terminal form remains true without an additional transport premise. The Bob-extended
model `N.Ξ.swap` reduces to the original model, and every primitive error of either player is
unchanged. -/
theorem exists_intro_bob_iteration
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ξ : BipartiteModel.{v} 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hMA : ∀ q, IsPVMIn (MA q).op) (hMB : ∀ q, IsPVMIn (MB q).op)
    (q : κ → ZMod 2) (hq : ∀ z, (P Z).eval z = q)
    (w : Bool) (hL : (L w).SupportedOn univ)
    {initial η δ : ℝ} (hi0 : 0 ≤ initial) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ)
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤
      initial)
    (hZ : introAliceZError projectPauli Z q Ξ MA ≤ η)
    (hhide : ∀ j : Fin ℓ, hidingBobError L w hL Ξ MB j ≤ δ)
    (hi : initial ≤ adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card ℓ)
    (hη : η ≤ adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card ℓ)
    (hδ : δ ≤ adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card ℓ)
    (n : ℕ) (hn : n ≤ ℓ) :
    ∃ (N : ModelOver.{u, v} 𝒜)
      (MN : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
        POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) N.𝒜))
      (_ : IntroPrefixInvariant (L w) n
        ((MN (QuestionType.introspect w, 0)).map introspectPair)),
      ‖N.Ξ.ψ‖ = 1 ∧ (∀ t, IsPVMIn (MN t).op) ∧
      1 - (N.Ξ.swap.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MN ≤
        adaptiveFailureBudget ℓ (TypeGraph.edges E X Z ℓ).card η δ initial n ∧
      introAliceZError projectPauli Z q N.Ξ.swap MA = introAliceZError projectPauli Z q Ξ MA ∧
      introBobZError projectPauli Z q N.Ξ.swap MN = introBobZError projectPauli Z q Ξ MB ∧
      (∀ (w' : Bool) (hL' : (L w').SupportedOn univ) (j : Fin ℓ),
        hidingAliceError L w' hL' N.Ξ.swap MA j = hidingAliceError L w' hL' Ξ MA j) ∧
      (∀ j : Fin ℓ, hidingBobError L w hL N.Ξ.swap MN j = hidingBobError L w hL Ξ MB j) ∧
      N.Ξ.swap.POVMReduces Ξ := by
  have hf : 1 - (Ξ.swap.reg (ι → F)).povmValue
      (parsedGame E X Z P L projectPauli D (transposePauliPredicate DP)) MB MA ≤ initial := by
    rw [parsedGame_value_swap]
    exact hfail
  obtain ⟨N, MN, IN, hNψ, hMN, hfailN, hzAN, hzBN, hhideN, hhideBN, hredN⟩ :=
    exists_intro_iteration E X Z P L projectPauli D (transposePauliPredicate DP) Ξ.swap hΞ
      MB MA hMB hMA q hq w hL hi0 hη0 hδ0 hf
      ((introBobZError_swap Ξ projectPauli Z q MA).trans_le hZ)
      (fun j => (hidingAliceError_swap Ξ L w hL MB j).trans_le (hhide j)) hi hη hδ n hn
  refine ⟨N, MN, IN, hNψ, hMN, ?_, ?_, ?_, fun w' hL' j => ?_, fun j => ?_, hredN.swap⟩
  · rw [← transposePauliPredicate_transpose DP, parsedGame_value_swap]
    exact hfailN
  · rw [introAliceZError_swap, hzBN, introBobZError_swap]
  · rw [introBobZError_swap, hzAN, introAliceZError_swap]
  · rw [hidingAliceError_swap, hhideBN w' hL', hidingBobError_swap]
  · rw [hidingBobError_swap, hhideN, hidingAliceError_swap]

end MIPRE.Introspection.TypedEstimates
end

end

/- MIPRE.Foundations.Introspection.TerminalOptionExtraction -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Extracting ordinary answers from terminal option-valued measurements

The adaptive invariant retains malformed answers as `none`. Mapping this
outcome to a fixed valid answer preserves projectivity and cannot decrease
the accepted mass of the original predicate. Applied to both concrete
terminal invariants, this constructs an original-game strategy directly
from the actual typed game, with no zero-malformed-mass assumption.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the completion of a
malformed outcome is a coarse-graining of a POVM in any ordered `⋆`-ring, and the acceptance
comparison is between Born probabilities of an auxiliary model `Ξ`. The terminal measurements are
played in the register model `Ξ.reg (ι → F)`, where their valid effects are the
`conditionalReadout`s of the auxiliary POVMs `terminalAuxPOVM` in the players' algebras `𝒜` and
`ℬ`; the extracted strategy is a projective strategy of `Ξ` itself, which replaces the matrix
statement's equality of local dimensions.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

section Completion
variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Replace a malformed auxiliary outcome by a fixed ordinary answer. -/
def completeOptionPOVM {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]
    (a₀ : A) (Q : POVMIn (Option A) R) : POVMIn A R :=
  Q.map (fun a => a.getD a₀)

theorem completeOptionPOVM_isPVM {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] (a₀ : A) (Q : POVMIn (Option A) R) (hQ : IsPVMIn Q.op) :
    IsPVMIn (completeOptionPOVM a₀ Q).op :=
  POVMIn.isPVMIn_map hQ (fun a => a.getD a₀)

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- Accepted valid outcomes remain accepted after completion; all newly
accepted malformed outcomes contribute nonnegative Born probabilities. -/
theorem option_valid_acceptance_le_complete (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
    (Q : POVMIn (Option A) 𝒜) (R : POVMIn (Option B) ℬ)
    (a₀ : A) (b₀ : B) (D : A → B → Bool) :
    (∑ a, ∑ b, (if D a b then (1 : ℝ) else 0) *
      Ψ.bornProb (Q.op (some a)) (R.op (some b))) ≤
      ∑ a, ∑ b, (if D a b then (1 : ℝ) else 0) *
        Ψ.bornProb ((completeOptionPOVM a₀ Q).op a) ((completeOptionPOVM b₀ R).op b) := by
  have hn (a : Option A) (b : Option B) :
      0 ≤ (if D (a.getD a₀) (b.getD b₀) then (1 : ℝ) else 0) *
        Ψ.bornProb (Q.op a) (R.op b) :=
    mul_nonneg (by split_ifs <;> norm_num) (Ψ.bornProb_nonneg (Q.op_nonneg a) (R.op_nonneg b))
  have hrow (a : Option A) :
      (∑ b : B, (if D (a.getD a₀) b then (1 : ℝ) else 0) *
        Ψ.bornProb (Q.op a) (R.op (some b))) ≤
      ∑ b : Option B, (if D (a.getD a₀) (b.getD b₀) then (1 : ℝ) else 0) *
        Ψ.bornProb (Q.op a) (R.op b) := by
    rw [Fintype.sum_option]
    exact le_add_of_nonneg_left (hn a none)
  unfold completeOptionPOVM
  rw [Ψ.sum_weight_bornProb_map]
  calc
    _ ≤ ∑ a : A, ∑ b : Option B,
        (if D a (b.getD b₀) then (1 : ℝ) else 0) * Ψ.bornProb (Q.op (some a)) (R.op b) :=
      Finset.sum_le_sum (fun a _ => hrow (some a))
    _ ≤ ∑ a : Option A, ∑ b : Option B,
        (if D (a.getD a₀) (b.getD b₀) then (1 : ℝ) else 0) * Ψ.bornProb (Q.op a) (R.op b) := by
      rw [Fintype.sum_option]
      exact le_add_of_nonneg_left (Finset.sum_nonneg (fun b _ => hn none b))

end Completion

section Readout
variable {I X Y A B : Type*}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  [Fintype Y] [DecidableEq Y] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B]
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- The actual question law converts the valid part of the readout test
into a lower bound on the completed ordinary-answer strategy. -/
theorem readoutAcceptance_le_completedValue (G : Game X Y A B)
    (f : I → X) (g : I → Y)
    (hμ : ∀ x y, G.μ x y = SampledGame.dist f g x y)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (Q : X → POVMIn (Option A) 𝒜) (R : Y → POVMIn (Option B) ℬ)
    (a₀ : A) (b₀ : B) :
    readoutAcceptance f g Ξ (fun x a => (Q x).op (some a))
      (fun y b => (R y).op (some b)) G.D ≤
        Ξ.povmValue G (fun x => completeOptionPOVM a₀ (Q x))
          (fun y => completeOptionPOVM b₀ (R y)) := by
  have he : readoutAcceptance f g Ξ (fun x a => (Q x).op (some a))
      (fun y b => (R y).op (some b)) G.D =
      ∑ x, ∑ y, G.μ x y * ∑ a, ∑ b, (if G.D x y a b then (1 : ℝ) else 0) *
        Ξ.bornProb ((Q x).op (some a)) ((R y).op (some b)) := by
    unfold readoutAcceptance
    simp_rw [bornProb_conditionalReadout f g Ξ]
    rw [Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    rw [hμ]
    ring
  rw [he]
  unfold BipartiteModel.povmValue BipartiteModel.condWin
  exact Finset.sum_le_sum (fun x _ => Finset.sum_le_sum (fun y _ =>
    mul_le_mul_of_nonneg_left
      (option_valid_acceptance_le_complete Ξ (Q x) (R y) a₀ b₀ (G.D x y))
      (G.μ_nonneg x y)))

end Readout

section Terminal
variable {F ι A PauliAnswer : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [DecidableEq A]
  [Fintype PauliAnswer] {ℓ : ℕ}

/-- A valid full-option outcome has a unique parsed-answer preimage. -/
theorem introspectPair_map_some {R : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] (N : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) R)
    (y : ι → F) (a : A) :
    (N.map TypedEstimates.introspectPair).op (some (y, a)) = N.op (.pair y a) := by
  rw [POVMIn.map_op]
  refine Finset.sum_eq_single (f := fun b => N.op b)
    (ParsedAnswer.pair y a) ?_ ?_
  · intro b hb hba
    have he : TypedEstimates.introspectPair b = some (y, a) := (mem_filter.mp hb).2
    cases b with
    | pauli p => cases he
    | read x z b => cases he
    | hide x z t => cases he
    | pair x b =>
      have h := Option.some.inj he
      have hx : x = y := congrArg Prod.fst h
      have hb : b = a := congrArg Prod.snd h
      subst x
      subst b
      exact False.elim (hba rfl)
  · intro h
    exact False.elim (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩))

variable {𝒜 : Type*} [Ring 𝒜] [StarRing 𝒜] [Algebra ℂ 𝒜] [PartialOrder 𝒜]
  [StarOrderedRing 𝒜] [StarProper 𝒜]

/-- The valid parsed effects of an actual terminal invariant have the
precise conditional readout form, regardless of malformed effects. -/
theorem IntroPrefixInvariant.terminal_parsed_pair
    {P : CL.CLFun F ι ℓ}
    {N : POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜)}
    (I : IntroPrefixInvariant P ℓ (N.map TypedEstimates.introspectPair))
    (hP : P.ExactlyOn univ)
    (y : ι → F) (a : A) :
    N.op (.pair y a) = conditionalReadout P.eval
      (fun y a => (terminalAuxPOVM hP I y).op (some a)) (y, a) := by
  rw [← introspectPair_map_some]
  exact I.terminal_some hP y a

end Terminal

namespace TypedExtraction
variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype PauliAnswer] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [StarProper 𝒜] [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]

/-- Both concrete terminal invariants construct an ordinary-answer original
strategy, a projective strategy of the auxiliary model. Completing malformed
outcomes costs no additional failure. -/
theorem exists_strategy_of_terminal_invariants
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (hL : ∀ w, (L w).ExactlyOn univ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (IA : IntroPrefixInvariant (L false) ℓ
      ((MA (QuestionType.introspect false, 0)).map TypedEstimates.introspectPair))
    (IB : IntroPrefixInvariant (L true) ℓ
      ((MB (QuestionType.introspect true, 0)).map TypedEstimates.introspectPair))
    {ε : ℝ} (hfail :
      1 - (Ξ.reg (ι → F)).povmValue (TypedEstimates.parsedGame E X Z P L projectPauli D DP)
        MA MB ≤ ε) :
    ∃ S : Ξ.ProjStrat G, 1 - (TypeGraph.edges E X Z ℓ).card * ε ≤ S.value := by
  let a₀ : A := Classical.choice inferInstance
  let QA := terminalAuxPOVM (hL false) IA
  let QB := terminalAuxPOVM (hL true) IB
  let RA := fun y => completeOptionPOVM a₀ (QA y)
  let RB := fun y => completeOptionPOVM a₀ (QB y)
  have hRA (y : ι → F) : IsPVMIn (RA y).op :=
    completeOptionPOVM_isPVM a₀ (QA y) (terminalAuxPOVM_isPVM (hL false) IA y)
  have hRB (y : ι → F) : IsPVMIn (RB y).op :=
    completeOptionPOVM_isPVM a₀ (QB y) (terminalAuxPOVM_isPVM (hL true) IB y)
  let S : Ξ.ProjStrat G :=
    { PA := RA, PB := RB, projA := hRA, projB := hRB, ψ_unit := hΞ }
  refine ⟨S, ?_⟩
  have hstate : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hf := cross_failure_le E X Z P L projectPauli D DP
    (Ξ.reg (ι → F)) hstate MA MB hfail
  have hc := condWin_cross_readout E X Z P L projectPauli D DP Ξ
    (fun y a => (QA y).op (some a)) (fun y a => (QB y).op (some a)) MA MB
    (fun y a => IA.terminal_parsed_pair (hL false) y a)
    (fun y a => IB.terminal_parsed_pair (hL true) y a)
  rw [BipartiteModel.condFail, hc] at hf
  have hv := readoutAcceptance_le_completedValue G (L false).eval (L true).eval
    (fun x y => (hμ x y).trans (sampled_dist_eq_clDist _ _ x y).symm)
    Ξ QA QB a₀ a₀
  rw [hD] at hv
  change 1 - (TypeGraph.edges E X Z ℓ).card * ε ≤ Ξ.povmValue G RA RB
  exact (by linarith : 1 - (TypeGraph.edges E X Z ℓ).card * ε ≤
    readoutAcceptance (L false).eval (L true).eval Ξ
      (fun y a => (QA y).op (some a))
      (fun y a => (QB y).op (some a)) D).trans hv

end TypedExtraction
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.AdaptiveTwoSidedIteration -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Both actual introspection measurements reach terminal form

Alice's false-role block is followed by Bob's true-role block. The second
block leaves the completed Alice measurement unchanged. All its primitive
inputs are transported from the original strategy, and a single numerical
recurrence accounts for the full `2 * ℓ` replacements.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): Alice's block returns a model
`N₁` over the second player's algebra, Bob's block, run on `N₁.Ξ`, a model `N₂` over `N₁`'s first
player's algebra, and the final model is `N₂.Ξ.swap`, which reduces to the original one. The matrix
version's product state `introTwoSidedState` has no counterpart.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

/-- Restarting the failure recurrence is exactly continuing it. -/
theorem adaptiveFailureBudget_add (r : ℕ) (edges z h initial : ℝ) (m n : ℕ) :
    adaptiveFailureBudget r edges z h initial (m + n) =
      adaptiveFailureBudget r edges z h
        (adaptiveFailureBudget r edges z h initial m) n := by
  induction n with
  | zero => simp only [Nat.add_zero, adaptiveFailureBudget]
  | succ n ih =>
      rw [Nat.add_succ, adaptiveFailureBudget_step, adaptiveFailureBudget_step, ih]

namespace TypedEstimates

universe u v

variable {PauliType PauliAnswer κ : Type*} {F ι A : Type}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type u} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
  [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]

/-- Two concrete projective measurement families with both terminal prefix
invariants, from actual game success and fixed primitive errors, in a model reducing to the
original one. No future measurement, structural invariant, or stage-success premise is
assumed. -/
theorem exists_intro_two_sided_iteration
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ξ : BipartiteModel.{v} 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hMA : ∀ q, IsPVMIn (MA q).op) (hMB : ∀ q, IsPVMIn (MB q).op)
    (q : κ → ZMod 2) (hq : ∀ z, (P Z).eval z = q)
    (hL : ∀ w, (L w).SupportedOn univ)
    {initial η δ : ℝ} (hi0 : 0 ≤ initial) (hη0 : 0 ≤ η) (hδ0 : 0 ≤ δ)
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤
      initial)
    (hZA : introAliceZError projectPauli Z q Ξ MA ≤ η)
    (hZB : introBobZError projectPauli Z q Ξ MB ≤ η)
    (hhideA : ∀ j : Fin ℓ, hidingAliceError L false (hL false) Ξ MA j ≤ δ)
    (hhideB : ∀ j : Fin ℓ, hidingBobError L true (hL true) Ξ MB j ≤ δ)
    (hi : initial ≤ adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card (2 * ℓ))
    (hη : η ≤ adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card (2 * ℓ))
    (hδ : δ ≤ adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card (2 * ℓ)) :
    ∃ (N₁ : ModelOver.{u, v} ℬ) (N₂ : ModelOver.{u, v} N₁.𝒜)
      (MAN : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
        POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) N₁.𝒜))
      (MBN : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
        POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) N₂.𝒜))
      (_ : IntroPrefixInvariant (L false) ℓ
        ((MAN (QuestionType.introspect false, 0)).map introspectPair))
      (_ : IntroPrefixInvariant (L true) ℓ
        ((MBN (QuestionType.introspect true, 0)).map introspectPair)),
      ‖N₂.Ξ.ψ‖ = 1 ∧ (∀ t, IsPVMIn (MAN t).op) ∧ (∀ t, IsPVMIn (MBN t).op) ∧
      1 - (N₂.Ξ.swap.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP)
          MAN MBN ≤
        adaptiveFailureBudget ℓ (TypeGraph.edges E X Z ℓ).card η δ initial (2 * ℓ) ∧
      N₂.Ξ.swap.POVMReduces Ξ := by
  have he : (0 : ℝ) ≤ (TypeGraph.edges E X Z ℓ).card := Nat.cast_nonneg _
  have hlevels : ℓ ≤ 2 * ℓ := by omega
  have ht := adaptiveSmallThreshold_antitone ℓ he hlevels
  obtain ⟨N₁, MAN, IA, hN₁, hMAN, hfA, hzA, _, _, hhB, hred₁⟩ := exists_intro_iteration
    E X Z P L projectPauli D DP Ξ hΞ MA MB hMA hMB q hq false (hL false)
    hi0 hη0 hδ0 hfail hZB hhideA (hi.trans ht) (hη.trans ht) (hδ.trans ht) ℓ le_rfl
  have hmid : adaptiveFailureBudget ℓ (TypeGraph.edges E X Z ℓ).card η δ initial ℓ ≤
      adaptiveSmallThreshold ℓ (TypeGraph.edges E X Z ℓ).card ℓ := by
    simpa only [show 2 * ℓ - ℓ = ℓ by omega] using
      adaptiveFailureBudget_le_threshold ℓ (2 * ℓ) he hi hη hδ ℓ hlevels
  obtain ⟨N₂, MBN, IB, hN₂, hMBN, hfB, _, _, _, _, hred₂⟩ := exists_intro_bob_iteration
    E X Z P L projectPauli D DP N₁.Ξ hN₁ MAN MB hMAN hMB q hq true (hL true)
    (adaptiveFailureBudget_nonneg ℓ ℓ _ η δ hi0) hη0 hδ0 hfA (hzA.trans_le hZA)
    (fun j => (hhB true (hL true) j).trans_le (hhideB j)) hmid (hη.trans ht) (hδ.trans ht)
    ℓ le_rfl
  refine ⟨N₁, N₂, MAN, MBN, IA, IB, hN₂, hMAN, hMBN, ?_,
    BipartiteModel.POVMReduces.trans hred₂ hred₁⟩
  have hsum := adaptiveFailureBudget_add ℓ (TypeGraph.edges E X Z ℓ).card η δ initial ℓ ℓ
  rw [← two_mul] at hsum
  exact hfB.trans_eq hsum.symm

end TypedEstimates
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.PrimitivePauliTransfer -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The tested Pauli loop supplies the second primitive Z estimate

The actual constant Pauli-Z loop compares both players' complete projected
answer alphabets. Combining it with Bob's extracted Z guarantee and the
exact computational-readout mirror yields Alice's Z guarantee. No additional
extraction hypothesis is needed when starting Bob's induction.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the register state is the
register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, the strategy is a pair of
POVM families of matrices over `ι → F` with entries in `Ξ`'s algebras, and the honest
computational readout enters as `smulKron 1 _` for either player. Its exact mirror is the vector
identity `coarseZ_registerState_mirror`, which turns the cross-party distance to the readout on
Bob's side into Alice's same-side error (`xSqNorm_eq_stateSqNorm_of_mirror`).
-/

noncomputable section
namespace MIPRE.Introspection.TypedEstimates
open Finset Matrix Classical
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ]

/-- Actual loop consistency transfers the primitive Z estimate to Alice,
including the malformed Pauli outcome. -/
theorem introAliceZError_le_of_bob [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
    [PartialOrder ℬ] [StarOrderedRing ℬ] [StarProper ℬ]
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ξ : BipartiteModel 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (q : κ → ZMod 2) (hq : ∀ z, (P Z).eval z = q)
    {ε η : ℝ}
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (hZ : introBobZError projectPauli Z q Ξ MB ≤ η) :
    introAliceZError projectPauli Z q Ξ MA ≤
      4 * (TypeGraph.edges E X Z ℓ).card * ε + 2 * η := by
  have hψ : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
  have hloop := constant_edge_agreement_estimate E X Z P
    (questionCheck L X Z projectPauli D DP) (Ξ.reg (ι → F)) hψ MA MB hfail
    (QuestionType.pauli Z) (QuestionType.pauli Z) q q hq hq
    (TypeGraph.adj_self E X Z (QuestionType.pauli Z))
    (pauliProjection projectPauli) (pauliProjection projectPauli)
    (fun a b hab => congrArg (pauliProjection projectPauli)
      (TypedPredicate.check_consistency L X Z projectPauli D (fun p s => DP p s q q) hab))
  have ht := sampling_replace_bob (Ξ.reg (ι → F))
    (fun z => ((MA (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z)
    (fun z => ((MB (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z)
    (fun z => smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z)) hloop hZ
  simp only [xSqNorm_eq_stateSqNorm_of_mirror _ _ _ _
    (coarseZ_registerState_mirror (some : (ι → F) → Option (ι → F)) _ Ξ)] at ht
  have heq : introAliceZError projectPauli Z q Ξ MA =
      ∑ z, (Ξ.reg (ι → F)).stateSqNorm
        (smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z) -
          ((MA (QuestionType.pauli Z, q)).map (pauliProjection projectPauli)).op z) :=
    Finset.sum_congr rfl fun _ _ => (Ξ.reg (ι → F)).stateSqNorm_sub_comm _ _
  rw [heq]
  linarith

end MIPRE.Introspection.TypedEstimates
end

end

/- MIPRE.Foundations.Introspection.PrimitiveSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-! # Finite-game introspection soundness from primitive Pauli estimates

The only operator estimates assumed here are the extracted Alice-X and
Bob-Z guarantees. Actual game success supplies all hiding estimates and
Alice-Z consistency. Both adaptive inductions and terminal extraction are
then constructed. The explicit power bound covers every nonnegative input
error, including errors outside the smallness threshold of the induction.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted register state
is the register model `Ξ.reg (ι → F)` of a normalized auxiliary model `Ξ`, and the value is that of
any value model `ω` dominating the POVM strategies of `Ξ`. The strategy terminal extraction builds
lives in the model the two iterations return, which reduces to `Ξ`
(`BipartiteModel.POVMReduces`), so `ω` dominates it too.
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

/-- A common budget for game failure, both Z estimates, and both hiding
estimates, depending only on the fixed depth and type-graph size. -/
def primitiveBudgetCoefficient (r : ℕ) (edges : ℝ) : ℝ :=
  3 + 8 * edges + 2 * TypedEstimates.hidingPauliBudget r edges 1 1

theorem primitiveBudgetCoefficient_bounds (r : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    1 ≤ primitiveBudgetCoefficient r edges ∧
    4 * edges + 2 ≤ primitiveBudgetCoefficient r edges ∧
    TypedEstimates.hidingPauliBudget r edges 1 1 ≤ primitiveBudgetCoefficient r edges ∧
    4 * edges + 2 * TypedEstimates.hidingPauliBudget r edges 1 1 ≤
      primitiveBudgetCoefficient r edges := by
  have hB : 0 ≤ TypedEstimates.hidingPauliBudget r edges 1 1 := by
    unfold TypedEstimates.hidingPauliBudget
    positivity
  unfold primitiveBudgetCoefficient
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem hidingPauliBudget_common (r : ℕ) (edges t : ℝ) :
    TypedEstimates.hidingPauliBudget r (edges * t) t t =
      TypedEstimates.hidingPauliBudget r edges 1 1 * t := by
  unfold TypedEstimates.hidingPauliBudget
  ring

/-- This coefficient includes terminal edge loss and the trivial large-error
regime, so no smallness premise remains in the soundness conclusion. -/
def primitiveSoundnessCoefficient (r : ℕ) (edges : ℝ) : ℝ :=
  (1 + edges) * adaptiveSoundnessCoefficient r edges (2 * r) *
    primitiveBudgetCoefficient r edges

theorem primitiveSoundnessCoefficient_one_le (r : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    1 ≤ primitiveSoundnessCoefficient r edges := by
  have hC := adaptiveSoundnessCoefficient_one_le r (2 * r) hE
  have hc := (primitiveBudgetCoefficient_bounds r hE).1
  have hfirst : 1 ≤ (1 + edges) * adaptiveSoundnessCoefficient r edges (2 * r) := by
    nlinarith [mul_nonneg hE (show 0 ≤ adaptiveSoundnessCoefficient r edges (2 * r) by linarith)]
  unfold primitiveSoundnessCoefficient
  nlinarith [mul_nonneg (sub_nonneg.mpr hfirst) (sub_nonneg.mpr hc)]

theorem primitiveSoundness_power_bounds (r : ℕ) {edges t : ℝ}
    (hE : 0 ≤ edges) (ht : 0 ≤ t) :
    let p := adaptiveSoundnessCoefficient r edges (2 * r) *
      iteratedRoot (3 * (2 * r)) (primitiveBudgetCoefficient r edges * t)
    p ≤ primitiveSoundnessCoefficient r edges * iteratedRoot (6 * r) t ∧
    edges * p ≤ primitiveSoundnessCoefficient r edges * iteratedRoot (6 * r) t := by
  dsimp only
  have hC := adaptiveSoundnessCoefficient_one_le r (2 * r) hE
  have hc := (primitiveBudgetCoefficient_bounds r hE).1
  have hR := iteratedRoot_nonneg (6 * r) ht
  have hroot := iteratedRoot_scale_le (6 * r) (t := t) hc
  have hn : 3 * (2 * r) = 6 * r := by omega
  rw [hn]
  have hp := mul_le_mul_of_nonneg_left hroot (by linarith :
    0 ≤ adaptiveSoundnessCoefficient r edges (2 * r))
  have hbase : 0 ≤ adaptiveSoundnessCoefficient r edges (2 * r) *
      (primitiveBudgetCoefficient r edges * iteratedRoot (6 * r) t) := by positivity
  unfold primitiveSoundnessCoefficient
  constructor
  · calc
      _ ≤ _ := hp
      _ ≤ (1 + edges) * (adaptiveSoundnessCoefficient r edges (2 * r) *
          (primitiveBudgetCoefficient r edges * iteratedRoot (6 * r) t)) :=
        le_mul_of_one_le_left hbase (by linarith)
      _ = _ := by ring
  · calc
      _ ≤ edges * (adaptiveSoundnessCoefficient r edges (2 * r) *
          (primitiveBudgetCoefficient r edges * iteratedRoot (6 * r) t)) :=
        mul_le_mul_of_nonneg_left hp hE
      _ ≤ (1 + edges) * (adaptiveSoundnessCoefficient r edges (2 * r) *
          (primitiveBudgetCoefficient r edges * iteratedRoot (6 * r) t)) :=
        mul_le_mul_of_nonneg_right (by linarith) hbase
      _ = _ := by ring

/-- The finite-game soundness loss has the paper's two-term error profile,
with constants uniform in the source game and the register dimension. -/
theorem exists_primitiveSoundness_errorProfile (r : ℕ) {edges a b : ℝ}
    (hE : 0 ≤ edges) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ a' b' : ℝ, 1 ≤ a' ∧ 0 < b' ∧ b' ≤ 1 ∧
      ∀ x ε : ℝ, 1 ≤ x → 0 ≤ ε →
        primitiveSoundnessCoefficient r edges *
          iteratedRoot (6 * r) (errorProfile a b x ε) ≤ errorProfile a' b' x ε := by
  refine ⟨powerCoefficient (primitiveSoundnessCoefficient r edges) a (rootExponent (6 * r)),
    b * rootExponent (6 * r), one_le_powerCoefficient _ _ _,
    (power_exponent_bounds hb0 hb1 (rootExponent_pos _) (rootExponent_le_one _)).1,
    (power_exponent_bounds hb0 hb1 (rootExponent_pos _) (rootExponent_le_one _)).2, ?_⟩
  intro x ε hx hε
  exact errorProfile_iteratedRoot (6 * r)
    (by linarith [primitiveSoundnessCoefficient_one_le r hE]) ha hx hε

namespace TypedEstimates
universe u v
variable {F ι A : Type} {PauliType PauliAnswer κ : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Fintype κ] [DecidableEq κ] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type u} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
  [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]

set_option maxHeartbeats 800000 in
/-- Complete finite-game soundness on an extracted register model, in every value model
dominating its POVM strategies. No hiding, prefix invariant, future measurement, or small-error
hypothesis is assumed. -/
theorem quantumValue_ge_of_primitive_pauli
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (hL : ∀ w, (L w).ExactlyOn univ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (ω : ValueModel) (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (Ξ : BipartiteModel.{v} 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (hω : ω.DominatesPOVM Ξ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hMA : ∀ q, IsPVMIn (MA q).op) (hMB : ∀ q, IsPVMIn (MB q).op)
    (qX qZ : κ → ZMod 2)
    (hqX : ∀ z, (P X).eval z = qX) (hqZ : ∀ z, (P Z).eval z = qZ)
    {t : ℝ} (ht : 0 ≤ t)
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ t)
    (hX : ∑ x, (Ξ.reg (ι → F)).stateSqNorm
      (((MA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op x -
        smulKron 1 (Honest.pauliXReadout x)) ≤ t)
    (hZ : introBobZError projectPauli Z qZ Ξ MB ≤ t) :
    1 - primitiveSoundnessCoefficient ℓ (TypeGraph.edges E X Z ℓ).card *
      iteratedRoot (6 * ℓ) t ≤ ω.val G := by
  let edges : ℝ := (TypeGraph.edges E X Z ℓ).card
  have hE : 0 ≤ edges := Nat.cast_nonneg _
  let c := primitiveBudgetCoefficient ℓ edges
  let s := c * t
  have hc := primitiveBudgetCoefficient_bounds ℓ hE
  have hs : 0 ≤ s := mul_nonneg (by linarith [hc.1]) ht
  have hts : t ≤ s := le_mul_of_one_le_left ht hc.1
  have hpay := primitiveSoundness_power_bounds ℓ hE ht
  rcases adaptiveSoundness_power_cases ℓ (2 * ℓ) hE hs
    (le_refl s) (le_refl s) (le_refl s) with ⟨hsmall, hbound⟩ | hlarge
  · have hZA : introAliceZError projectPauli Z qZ Ξ MA ≤ s := by
      apply (introAliceZError_le_of_bob E X Z P L projectPauli D DP
        Ξ hΞ MA MB qZ hqZ hfail hZ).trans
      calc
        _ = (4 * edges + 2) * t := by dsimp [edges]; ring
        _ ≤ s := mul_le_mul_of_nonneg_right hc.2.1 ht
    have hhide (w : Bool) (j : Fin ℓ) := hiding_register_rigidity_of_pauli
      E X Z P L projectPauli D DP Ξ hΞ MA MB hfail qX qZ hqX hqZ
      (hMA _) hX hZ w (hL w).supportedOn (hMA _) (fun j => hMA _) (fun j => hMB _) j
    have hhA (j : Fin ℓ) : hidingAliceError L false (hL false).supportedOn Ξ MA j ≤ s := by
      apply (hhide false j).2.trans
      rw [hidingPauliBudget_common]
      calc
        _ = (4 * edges + 2 * hidingPauliBudget ℓ edges 1 1) * t := by dsimp [edges]; ring
        _ ≤ s := mul_le_mul_of_nonneg_right hc.2.2.2 ht
    have hhB (j : Fin ℓ) : hidingBobError L true (hL true).supportedOn Ξ MB j ≤ s := by
      apply (hhide true j).1.trans
      rw [hidingPauliBudget_common]
      exact mul_le_mul_of_nonneg_right hc.2.2.1 ht
    obtain ⟨N₁, N₂, MAN, MBN, IA, IB, hN₂, _, _, hf, hred⟩ := exists_intro_two_sided_iteration
      E X Z P L projectPauli D DP Ξ hΞ MA MB hMA hMB qZ hqZ
      (fun w => (hL w).supportedOn) hs hs hs (hfail.trans hts) hZA
      (hZ.trans hts) hhA hhB hsmall hsmall hsmall
    obtain ⟨S, hS⟩ := TypedExtraction.exists_strategy_of_terminal_invariants
      E X Z P L hL projectPauli D DP G hμ hD N₂.Ξ.swap hN₂ MAN MBN IA IB hf
    have hbudget := (mul_le_mul_of_nonneg_left hbound hE).trans hpay.2
    have hvalue : S.value ≤ ω.val G :=
      ValueModel.DominatesPOVM.dominates (ValueModel.DominatesPOVM.of_povmReduces hred hω) G S
    exact (by linarith : 1 - primitiveSoundnessCoefficient ℓ edges *
      iteratedRoot (6 * ℓ) t ≤ S.value).trans hvalue
  · have htotal := hlarge.trans hpay.1
    exact (by linarith : 1 - primitiveSoundnessCoefficient ℓ edges *
      iteratedRoot (6 * ℓ) t ≤ 0).trans (ω.nonneg G)

/-- The composed soundness theorem in the original two-term profile. Its
exponent and coefficient depend only on depth, graph size, and the primitive
QLD profile constants. -/
theorem quantumValue_ge_of_primitive_profile
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (hL : ∀ w, (L w).ExactlyOn univ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (ω : ValueModel) (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (Ξ : BipartiteModel.{v} 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (hω : ω.DominatesPOVM Ξ)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hMA : ∀ q, IsPVMIn (MA q).op) (hMB : ∀ q, IsPVMIn (MB q).op)
    (qX qZ : κ → ZMod 2)
    (hqX : ∀ z, (P X).eval z = qX) (hqZ : ∀ z, (P Z).eval z = qZ)
    {a b x ε : ℝ} (ha : 0 ≤ a) (hx : 1 ≤ x) (hε : 0 ≤ ε)
    (hfail : 1 - (Ξ.reg (ι → F)).povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤
      errorProfile a b x ε)
    (hX : ∑ z, (Ξ.reg (ι → F)).stateSqNorm
      (((MA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (Honest.pauliXReadout z)) ≤ errorProfile a b x ε)
    (hZ : introBobZError projectPauli Z qZ Ξ MB ≤ errorProfile a b x ε) :
    1 - errorProfile
      (powerCoefficient (primitiveSoundnessCoefficient ℓ (TypeGraph.edges E X Z ℓ).card)
        a (rootExponent (6 * ℓ)))
      (b * rootExponent (6 * ℓ)) x ε ≤ ω.val G := by
  have hv := quantumValue_ge_of_primitive_pauli E X Z P L hL projectPauli D DP
    ω G hμ hD Ξ hΞ hω MA MB hMA hMB qX qZ hqX hqZ
    (errorProfile_nonneg ha (by linarith) hε) hfail hX hZ
  have hC := primitiveSoundnessCoefficient_one_le ℓ
    (Nat.cast_nonneg (α := ℝ) (TypeGraph.edges E X Z ℓ).card)
  have hp := errorProfile_iteratedRoot (C := primitiveSoundnessCoefficient ℓ
    (TypeGraph.edges E X Z ℓ).card) (b := b) (6 * ℓ)
    (by linarith) ha hx hε
  linarith

end TypedEstimates
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.ExtractedStateSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Soundness before replacing the extracted state

The primitive measurement guarantees may hold on the actual extracted
state, which is only approximately an EPR register tensored with an
auxiliary state. Both the game value and the two complete Pauli families
are transferred here, with no answer-cardinality factor. The resulting
original-game bound has one additional square root and covers all errors.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the extracted state is a unit
vector `φ` of the register model `Ξ.reg (ι → F)`, near its state, and the strategy and its
guarantees live in the register model with that state (`BipartiteModel.withState`).
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

/-- The coefficient after transferring the extracted state and measurements. -/
def extractedSoundnessCoefficient (r : ℕ) (edges : ℝ) : ℝ :=
  20 * primitiveSoundnessCoefficient r edges

theorem extractedSoundnessCoefficient_one_le (r : ℕ) {edges : ℝ} (hE : 0 ≤ edges) :
    1 ≤ extractedSoundnessCoefficient r edges := by
  unfold extractedSoundnessCoefficient
  linarith [primitiveSoundnessCoefficient_one_le r hE]

/-- One additional square root pays for the initial state transfer. -/
theorem extractedSoundness_power_bound (r : ℕ) {edges t : ℝ} (hE : 0 ≤ edges) :
    primitiveSoundnessCoefficient r edges * iteratedRoot (6 * r) (20 * Real.sqrt t) ≤
      extractedSoundnessCoefficient r edges * iteratedRoot (6 * r + 1) t := by
  have h := iteratedRoot_scale_le (6 * r) (t := Real.sqrt t) (by norm_num : (1 : ℝ) ≤ 20)
  have hC := primitiveSoundnessCoefficient_one_le r hE
  have hmul := mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ primitiveSoundnessCoefficient r edges)
  rw [iteratedRoot_add]
  change _ ≤ extractedSoundnessCoefficient r edges * iteratedRoot (6 * r) (Real.sqrt t)
  exact hmul.trans_eq (by unfold extractedSoundnessCoefficient; ring)

/-- Uniform constants for the profile after state transfer and both inductions. -/
theorem exists_extractedSoundness_errorProfile (r : ℕ) {edges a b : ℝ}
    (hE : 0 ≤ edges) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ a' b' : ℝ, 1 ≤ a' ∧ 0 < b' ∧ b' ≤ 1 ∧
      ∀ x ε : ℝ, 1 ≤ x → 0 ≤ ε →
        extractedSoundnessCoefficient r edges *
          iteratedRoot (6 * r + 1) (errorProfile a b x ε) ≤ errorProfile a' b' x ε := by
  refine ⟨powerCoefficient (extractedSoundnessCoefficient r edges) a (rootExponent (6 * r + 1)),
    b * rootExponent (6 * r + 1), one_le_powerCoefficient _ _ _,
    (power_exponent_bounds hb0 hb1 (rootExponent_pos _) (rootExponent_le_one _)).1,
    (power_exponent_bounds hb0 hb1 (rootExponent_pos _) (rootExponent_le_one _)).2, ?_⟩
  intro x ε hx hε
  exact errorProfile_iteratedRoot (6 * r + 1)
    (by linarith [extractedSoundnessCoefficient_one_le r hE]) ha hx hε

namespace TypedEstimates
universe u v
variable {F ι A : Type} {PauliType PauliAnswer κ : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Fintype κ] [DecidableEq κ] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type u} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
  [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]

set_option maxHeartbeats 800000 in
/-- Original-game soundness from an actual extracted state and its primitive
X/Z guarantees. The ideal register-state estimates are conclusions of this
proof, rather than hypotheses on the output of QLD extraction. -/
theorem quantumValue_ge_of_extracted_state
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (hL : ∀ w, (L w).ExactlyOn univ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (ω : ValueModel) (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (Ξ : BipartiteModel.{v} 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (hω : ω.DominatesPOVM Ξ) (φ : (Ξ.reg (ι → F)).H) (hφ : ‖φ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) 𝒜))
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) (Matrix (ι → F) (ι → F) ℬ))
    (hMA : ∀ q, IsPVMIn (MA q).op) (hMB : ∀ q, IsPVMIn (MB q).op)
    (qX qZ : κ → ZMod 2)
    (hqX : ∀ z, (P X).eval z = qX) (hqZ : ∀ z, (P Z).eval z = qZ)
    {t : ℝ} (ht : 0 ≤ t)
    (hstate : ‖φ - (Ξ.reg (ι → F)).ψ‖ ^ 2 ≤ t)
    (hfail : 1 - ((Ξ.reg (ι → F)).withState φ).povmValue
      (parsedGame E X Z P L projectPauli D DP) MA MB ≤ t)
    (hX : ∑ x, ((Ξ.reg (ι → F)).withState φ).stateSqNorm
      (((MA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op x -
        smulKron 1 (Honest.pauliXReadout x)) ≤ t)
    (hZ : ∑ z, ((Ξ.reg (ι → F)).withState φ).swap.stateSqNorm
      (((MB (QuestionType.pauli Z, qZ)).map (pauliProjection projectPauli)).op z -
        smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z)) ≤ t) :
    1 - extractedSoundnessCoefficient ℓ (TypeGraph.edges E X Z ℓ).card *
      iteratedRoot (6 * ℓ + 1) t ≤ ω.val G := by
  have hE : (0 : ℝ) ≤ (TypeGraph.edges E X Z ℓ).card := Nat.cast_nonneg _
  have hC := extractedSoundnessCoefficient_one_le ℓ hE
  by_cases ht1 : t ≤ 1
  · have hs := Real.sqrt_nonneg t
    have htr : t ≤ Real.sqrt t := by
      simpa only [iteratedRoot] using self_le_iteratedRoot 1 ht ht1
    let Ψ := (Ξ.reg (ι → F)).withState φ
    have hreg : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
    have hf := povmValue_failure_transfer Ψ (parsedGame E X Z P L projectPauli D DP)
      (Ξ.reg (ι → F)).ψ hφ hreg MA MB hMA hMB hfail hstate
    have hx := sum_stateSqNorm_state_transfer_le Ψ (Ξ.reg (ι → F)).ψ
      (POVMIn.isPVMIn_map (hMA (QuestionType.pauli X, qX)) (pauliProjection projectPauli))
      (Honest.pauliXReadout_isPVM (F := F) (ι := ι)).toIn.smulKron_one hX hstate
    have hz := sum_bob_snorm_state_transfer_le Ψ (Ξ.reg (ι → F)).ψ
      (POVMIn.isPVMIn_map (hMB (QuestionType.pauli Z, qZ)) (pauliProjection projectPauli))
      (readout_isPVM (some : (ι → F) → Option (ι → F))).toIn.smulKron_one hZ hstate
    have hv := quantumValue_ge_of_primitive_pauli E X Z P L hL projectPauli D DP
      ω G hμ hD Ξ hΞ hω MA MB hMA hMB qX qZ hqX hqZ
      (show 0 ≤ 20 * Real.sqrt t by positivity)
      (hf.trans (by linarith)) (hx.trans (by linarith)) (hz.trans (by linarith))
    have hp := extractedSoundness_power_bound ℓ (t := t) hE
    linarith
  · have hroot : 1 ≤ iteratedRoot (6 * ℓ + 1) t := by
      simpa only [iteratedRoot_one] using iteratedRoot_mono (6 * ℓ + 1) (le_of_not_ge ht1)
    have hp : 1 ≤ extractedSoundnessCoefficient ℓ (TypeGraph.edges E X Z ℓ).card *
        iteratedRoot (6 * ℓ + 1) t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hroot)]
    exact (by linarith : 1 - extractedSoundnessCoefficient ℓ
      (TypeGraph.edges E X Z ℓ).card * iteratedRoot (6 * ℓ + 1) t ≤ 0).trans (ω.nonneg G)

end TypedEstimates
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.IsometricSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Introspection soundness from local-isometry image estimates

This assembles the actual transported strategy and its image-complement
completion. Primitive estimates can be stated on the ideal register state,
as in Pauli extraction, for the image effects of the original measurements.
No future normalized measurement or transported game-success assumption is
required. The full projected answer alphabet includes malformed outcomes.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the original strategy lives in
any model `M`, and the local isometries are one local isometry of models `Φ` from `M` into the
register model `Ξ.reg (ι → F)`. Its homomorphisms are not unital, so the transported measurements
are completed by the image complement (`LocalIsometry.transportA`), whose mass the state distance
controls (`IsometricCompletionError`).
-/

noncomputable section
namespace MIPRE.Introspection.TypedEstimates
open Finset Matrix Classical
set_option linter.unusedSectionVars false
universe u v
variable {F ι A : Type} {PauliType PauliAnswer κ : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Fintype κ] [DecidableEq κ] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type u} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
  [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]
variable {𝒞₀ 𝒜₀ ℬ₀ : Type*} [Ring 𝒞₀] [StarRing 𝒞₀] [Algebra ℂ 𝒞₀] [Ring 𝒜₀] [StarRing 𝒜₀]
  [Algebra ℂ 𝒜₀] [Ring ℬ₀] [StarRing ℬ₀] [Algebra ℂ ℬ₀] [PartialOrder 𝒜₀] [StarOrderedRing 𝒜₀]
  [PartialOrder ℬ₀] [StarOrderedRing ℬ₀]

/-- The complete finite-game soundness argument with the original strategy
and an actual local isometry. Primitive image estimates and the state bound
are the only extraction inputs; all subsequent strategies are constructed. -/
theorem quantumValue_ge_of_isometric_images
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (hL : ∀ w, (L w).ExactlyOn univ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (ω : ValueModel) (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (Ξ : BipartiteModel.{v} 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (hω : ω.DominatesPOVM Ξ) (M : BipartiteModel 𝒞₀ 𝒜₀ ℬ₀) (hM : ‖M.ψ‖ = 1)
    (Φ : BipartiteModel.LocalIsometry M (Ξ.reg (ι → F)))
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜₀)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ₀)
    (hMA : ∀ q, IsPVMIn (MA q).op) (hMB : ∀ q, IsPVMIn (MB q).op)
    (qX qZ : κ → ZMod 2)
    (hqX : ∀ z, (P X).eval z = qX) (hqZ : ∀ z, (P Z).eval z = qZ)
    {t : ℝ} (ht : 0 ≤ t)
    (hstate : ‖Φ.W M.ψ - (Ξ.reg (ι → F)).ψ‖ ^ 2 ≤ t)
    (hfail : 1 - M.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ t)
    (hX : ∑ x, (Ξ.reg (ι → F)).stateSqNorm
      (Φ.ΦA (((MA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op x) -
        smulKron 1 (Honest.pauliXReadout x)) ≤ t)
    (hZ : ∑ z, (Ξ.reg (ι → F)).swap.stateSqNorm
      (Φ.ΦB (((MB (QuestionType.pauli Z, qZ)).map (pauliProjection projectPauli)).op z) -
        smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z)) ≤ t) :
    1 - extractedSoundnessCoefficient ℓ (TypeGraph.edges E X Z ℓ).card *
      iteratedRoot (6 * ℓ + 1) t ≤ ω.val G := by
  have hE : (0 : ℝ) ≤ (TypeGraph.edges E X Z ℓ).card := Nat.cast_nonneg _
  have hC := extractedSoundnessCoefficient_one_le ℓ hE
  by_cases ht1 : t ≤ 1
  · let a₀ : ParsedAnswer (ι → F) A PauliAnswer := .pair 0 (Classical.choice inferInstance)
    let NA := fun q => Φ.transportA a₀ (MA q) (hMA q)
    let NB := fun q => Φ.transportB a₀ (MB q) (hMB q)
    have hNA q : IsPVMIn (NA q).op := Φ.isPVMIn_transportA a₀ (MA q) (hMA q)
    have hNB q : IsPVMIn (NB q).op := Φ.isPVMIn_transportB a₀ (MB q) (hMB q)
    have hnψ : ‖Φ.W M.ψ‖ = 1 := by rw [Φ.norm_W_ψ, hM]
    have hreg : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
    have hfi : 1 - ((Ξ.reg (ι → F)).withState (Φ.W M.ψ)).povmValue
        (parsedGame E X Z P L projectPauli D DP) NA NB ≤ t := by
      rw [Φ.povmValue_transport (parsedGame E X Z P L projectPauli D DP) a₀ a₀ MA MB hMA hMB]
      exact hfail
    have hf := povmValue_failure_transfer ((Ξ.reg (ι → F)).withState (Φ.W M.ψ))
      (parsedGame E X Z P L projectPauli D DP) (Ξ.reg (ι → F)).ψ hnψ hreg NA NB hNA hNB hfi
      hstate
    have hx := isometricEffect_alice_error_le Φ (pauliProjection projectPauli a₀)
      (fun x => ((MA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op x)
      (fun x => smulKron 1 (Honest.pauliXReadout x)) hX hstate
    have hz := isometricEffect_bob_error_le Φ (pauliProjection projectPauli a₀)
      (fun z => ((MB (QuestionType.pauli Z, qZ)).map (pauliProjection projectPauli)).op z)
      (fun z => smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z)) hZ hstate
    have heA (x : Option (ι → F)) :
        ((NA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op x =
          Φ.transportOpA (pauliProjection projectPauli a₀)
            ((MA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op x :=
      transportA_map_op Φ a₀ _ (hMA _) _ x
    have heB (z : Option (ι → F)) :
        ((NB (QuestionType.pauli Z, qZ)).map (pauliProjection projectPauli)).op z =
          Φ.swap.transportOpA (pauliProjection projectPauli a₀)
            ((MB (QuestionType.pauli Z, qZ)).map (pauliProjection projectPauli)).op z :=
      transportA_map_op Φ.swap a₀ _ (hMB _) _ z
    have hx' : ∑ x, (Ξ.reg (ι → F)).stateSqNorm
        (((NA (QuestionType.pauli X, qX)).map (pauliProjection projectPauli)).op x -
          smulKron 1 (Honest.pauliXReadout x)) ≤ 4 * t := by
      simp_rw [heA]
      exact hx.trans_eq (by ring)
    have hz' : introBobZError projectPauli Z qZ Ξ NB ≤ 4 * t := by
      unfold introBobZError
      simp_rw [heB]
      exact hz.trans_eq (by ring)
    have hs := Real.sqrt_nonneg t
    have htr : t ≤ Real.sqrt t := by
      simpa only [iteratedRoot] using self_le_iteratedRoot 1 ht ht1
    have hv := quantumValue_ge_of_primitive_pauli E X Z P L hL projectPauli D DP
      ω G hμ hD Ξ hΞ hω NA NB hNA hNB qX qZ hqX hqZ
      (show 0 ≤ 20 * Real.sqrt t by positivity)
      (hf.trans (by linarith)) (hx'.trans (by linarith)) (hz'.trans (by linarith))
    have hp := extractedSoundness_power_bound ℓ (t := t) hE
    linarith
  · have hroot : 1 ≤ iteratedRoot (6 * ℓ + 1) t := by
      simpa only [iteratedRoot_one] using iteratedRoot_mono (6 * ℓ + 1) (le_of_not_ge ht1)
    have hp : 1 ≤ extractedSoundnessCoefficient ℓ (TypeGraph.edges E X Z ℓ).card *
        iteratedRoot (6 * ℓ + 1) t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr hroot)]
    exact (by linarith : 1 - extractedSoundnessCoefficient ℓ
      (TypeGraph.edges E X Z ℓ).card * iteratedRoot (6 * ℓ + 1) t ≤ 0).trans (ω.nonneg G)

end MIPRE.Introspection.TypedEstimates
end

end

/- MIPRE.Foundations.Introspection.ValidPauliSoundness -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Finite introspection soundness from valid-answer Pauli extraction

This is the extraction interface used in the paper: an unsquared state
distance and measurement errors summed only over valid full-register
answers. Every other raw answer, and the isometric image complement, is
accounted for by the proof. The local isometries and their estimates are
inputs; existence of those data is the separate Pauli soundness theorem.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the strategy lives in any model
`M`, the local isometries are one local isometry of models into the register model `Ξ.reg (ι → F)`
of a normalized auxiliary model `Ξ`, and the value is that of any value model dominating the POVM
strategies of `Ξ`. This is the shape of the conclusion of the Pauli basis test in a model
(`QLD.Extraction`).
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

def validSoundnessCoefficient (r : ℕ) (edges : ℝ) : ℝ :=
  6 * extractedSoundnessCoefficient r edges

theorem validSoundnessCoefficient_one_le (r : ℕ) {edges : ℝ} (he : 0 ≤ edges) :
    1 ≤ validSoundnessCoefficient r edges := by
  have h := extractedSoundnessCoefficient_one_le r he
  unfold validSoundnessCoefficient
  linarith

/-- The valid-answer interface retains the paper's two-term power profile,
with constants uniform in the source and register dimensions. -/
theorem exists_validSoundness_errorProfile (r : ℕ) {edges a b : ℝ}
    (hE : 0 ≤ edges) (ha : 0 ≤ a) (hb0 : 0 < b) (hb1 : b ≤ 1) :
    ∃ a' b' : ℝ, 1 ≤ a' ∧ 0 < b' ∧ b' ≤ 1 ∧
      ∀ x ε : ℝ, 1 ≤ x → 0 ≤ ε →
        validSoundnessCoefficient r edges *
          iteratedRoot (6 * r + 2) (errorProfile a b x ε) ≤ errorProfile a' b' x ε := by
  refine ⟨powerCoefficient (validSoundnessCoefficient r edges) a (rootExponent (6 * r + 2)),
    b * rootExponent (6 * r + 2), one_le_powerCoefficient _ _ _,
    (power_exponent_bounds hb0 hb1 (rootExponent_pos _) (rootExponent_le_one _)).1,
    (power_exponent_bounds hb0 hb1 (rootExponent_pos _) (rootExponent_le_one _)).2, ?_⟩
  intro x ε hx hε
  exact errorProfile_iteratedRoot (6 * r + 2)
    (by linarith [validSoundnessCoefficient_one_le r hE]) ha hx hε

namespace TypedEstimates
universe u v
variable {F ι A : Type} {PauliType PauliAnswer κ : Type*}
  [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] [Fintype A] [Nonempty A]
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Fintype κ] [DecidableEq κ] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type u} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [StarModule ℂ 𝒜] [PartialOrder 𝒜] [StarOrderedRing 𝒜] [StarProper 𝒜]
  [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [StarModule ℂ ℬ] [PartialOrder ℬ] [StarOrderedRing ℬ]
  [StarProper ℬ]
variable {𝒞₀ 𝒜₀ ℬ₀ : Type*} [Ring 𝒞₀] [StarRing 𝒞₀] [Algebra ℂ 𝒞₀] [Ring 𝒜₀] [StarRing 𝒜₀]
  [Algebra ℂ 𝒜₀] [Ring ℬ₀] [StarRing ℬ₀] [Algebra ℂ ℬ₀] [PartialOrder 𝒜₀] [StarOrderedRing 𝒜₀]
  [PartialOrder ℬ₀] [StarOrderedRing ℬ₀]

/-- Complete finite-game soundness from the valid-answer, unsquared-distance
form of Pauli extraction. No zero-malformed-mass assumption is required. -/
theorem quantumValue_ge_of_valid_isometric_images
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (hL : ∀ w, (L w).ExactlyOn univ)
    (projectPauli : PauliAnswer → ι → F)
    (validPauli : (ι → F) → PauliAnswer)
    (hvalid : ∀ x, projectPauli (validPauli x) = x)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (ω : ValueModel) (G : Game (ι → F) (ι → F) A A)
    (hμ : ∀ x y, G.μ x y = CL.clDist (L false).eval (L true).eval x y)
    (hD : G.D = D) (Ξ : BipartiteModel.{v} 𝒞 𝒜 ℬ) (hΞ : ‖Ξ.ψ‖ = 1)
    (hω : ω.DominatesPOVM Ξ) (M : BipartiteModel 𝒞₀ 𝒜₀ ℬ₀) (hM : ‖M.ψ‖ = 1)
    (Φ : BipartiteModel.LocalIsometry M (Ξ.reg (ι → F)))
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜₀)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ₀)
    (hMA : ∀ q, IsPVMIn (MA q).op) (hMB : ∀ q, IsPVMIn (MB q).op)
    (qX qZ : κ → ZMod 2)
    (hqX : ∀ z, (P X).eval z = qX) (hqZ : ∀ z, (P Z).eval z = qZ)
    {t : ℝ} (ht : 0 ≤ t)
    (hstate : ‖Φ.W M.ψ - (Ξ.reg (ι → F)).ψ‖ ≤ t)
    (hfail : 1 - M.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ t)
    (hX : ∑ x, (Ξ.reg (ι → F)).stateSqNorm
      (Φ.ΦA ((MA (QuestionType.pauli X, qX)).op (.pauli (validPauli x))) -
        smulKron 1 (Honest.pauliXReadout (some x))) ≤ t)
    (hZ : ∑ z, (Ξ.reg (ι → F)).swap.stateSqNorm
      (Φ.ΦB ((MB (QuestionType.pauli Z, qZ)).op (.pauli (validPauli z))) -
        smulKron 1 (readout (some : (ι → F) → Option (ι → F)) (some z))) ≤ t) :
    1 - validSoundnessCoefficient ℓ (TypeGraph.edges E X Z ℓ).card *
      iteratedRoot (6 * ℓ + 2) t ≤ ω.val G := by
  have hE : (0 : ℝ) ≤ (TypeGraph.edges E X Z ℓ).card := Nat.cast_nonneg _
  by_cases ht1 : t ≤ 1
  · have hreg : ‖(Ξ.reg (ι → F)).ψ‖ = 1 := by rw [BipartiteModel.norm_reg_ψ, hΞ]
    have hv (x : ι → F) : pauliProjection projectPauli
        (ParsedAnswer.pauli (A := A) (validPauli x)) = some x := by
      simp only [pauliProjection, hvalid]
    have hx := isometric_valid_outcome_alice_error_le Φ hreg
      (MA (QuestionType.pauli X, qX)) (pauliProjection projectPauli)
      (fun x => .pauli (validPauli x)) hv (fun x => smulKron 1 (Honest.pauliXReadout x))
      (Honest.pauliXReadout_isPVM (F := F) (ι := ι)).toIn.smulKron_one
      (by rw [Honest.pauliXReadout_none, smulKron_zero_right]) hX
    have hz := isometric_valid_outcome_bob_error_le Φ hreg
      (MB (QuestionType.pauli Z, qZ)) (pauliProjection projectPauli)
      (fun x => .pauli (validPauli x)) hv
      (fun z => smulKron 1 (readout (some : (ι → F) → Option (ι → F)) z))
      (readout_isPVM (some : (ι → F) → Option (ι → F))).toIn.smulKron_one
      (by simp [readout, smulKron_zero_right]) hZ
    have hs := Real.sqrt_nonneg t
    have htr : t ≤ Real.sqrt t := by
      simpa only [iteratedRoot] using self_le_iteratedRoot 1 ht ht1
    have hstate' : ‖Φ.W M.ψ - (Ξ.reg (ι → F)).ψ‖ ^ 2 ≤ 6 * Real.sqrt t := by
      nlinarith [norm_nonneg (Φ.W M.ψ - (Ξ.reg (ι → F)).ψ), mul_nonneg ht (sub_nonneg.mpr ht1)]
    have hout := quantumValue_ge_of_isometric_images E X Z P L hL projectPauli D DP
      ω G hμ hD Ξ hΞ hω M hM Φ MA MB hMA hMB qX qZ hqX hqZ
      (show 0 ≤ 6 * Real.sqrt t by positivity) hstate' (hfail.trans (by linarith))
      (hx.trans (show 2 * t + 4 * Real.sqrt t ≤ 6 * Real.sqrt t by linarith))
      (hz.trans (by linarith))
    have hr := iteratedRoot_scale_le (6 * ℓ + 1) (c := 6) (t := Real.sqrt t) (by norm_num)
    have he : iteratedRoot (6 * ℓ + 1) (Real.sqrt t) = iteratedRoot (6 * ℓ + 2) t := by
      simpa only [Nat.add_assoc, iteratedRoot] using
        (iteratedRoot_add (6 * ℓ + 1) 1 t).symm
    rw [he] at hr
    have hc := extractedSoundnessCoefficient_one_le ℓ hE
    unfold validSoundnessCoefficient
    nlinarith
  · have hc := validSoundnessCoefficient_one_le ℓ hE
    have hr : 1 ≤ iteratedRoot (6 * ℓ + 2) t := by
      simpa only [iteratedRoot_one] using iteratedRoot_mono (6 * ℓ + 2) (le_of_not_ge ht1)
    have hp : 1 ≤ validSoundnessCoefficient ℓ (TypeGraph.edges E X Z ℓ).card *
        iteratedRoot (6 * ℓ + 2) t := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hr)]
    exact (by linarith : 1 - validSoundnessCoefficient ℓ
      (TypeGraph.edges E X Z ℓ).card * iteratedRoot (6 * ℓ + 2) t ≤ 0).trans (ω.nonneg G)

end TypedEstimates
end MIPRE.Introspection
end

end


