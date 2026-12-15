-- Prove2me | Definitions.hex_49.hex_bf.Def_NCTBatch176
-- name    : NCTBatch176
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:38:32.750106+00:00
-- url     : https://prove2.me/theorems/49bff766-ecbd-52ca-8d58-4f274afd4a62
-- title:
--   Restricting Pauli outcomes to the original question space
-- statement:
--   The restriction maps convert extended register outcomes to answers for the source questions. The error estimates account for outcomes outside the valid set.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/SourceReindex.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.PauliRestriction, MIPRE.Foundations.Introspection.ValidOutcomeError.

import Definitions.hex_44.hex_a4.Def_NCTBatch157
import Definitions.hex_60.hex_50.Def_NCTBatch067
import Definitions.hex_aa.hex_c7.Def_NCTBatch115
import Definitions.hex_06.hex_b2.Def_NCTBatch038
import Definitions.hex_f4.hex_19.Def_NCTSof02

/- MIPRE.Foundations.Introspection.PauliRestriction -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Restricting a parsed introspection strategy to its Pauli tests

Malformed outer answer constructors are completed at a fixed Pauli answer.
Every originally accepted Pauli answer pair remains accepted, including on
loops, where the parsed predicate checks both consistency and the Pauli rule.
The uniform full type graph bounds the mean failure along each of its edges.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Matrix Classical
set_option linter.unusedSectionVars false

section Completion
variable {V A PA : Type*} [Fintype V] [Fintype A] [Fintype PA] [DecidableEq PA]
  {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

/-- Retain an actual Pauli answer and complete every other constructor. -/
def completePauliAnswer (a₀ : PA) : ParsedAnswer V A PA → PA
  | .pauli a => a
  | _ => a₀

/-- The parsed measurement coarse-grained along `completePauliAnswer a₀`, in any ordered
`⋆`-ring: either player's algebra. -/
def completePauliPOVM (a₀ : PA) (M : POVMIn (ParsedAnswer V A PA) R) : POVMIn PA R :=
  M.map (completePauliAnswer a₀)

theorem completePauliPOVM_isPVM (a₀ : PA) (M : POVMIn (ParsedAnswer V A PA) R)
    (hM : IsPVMIn M.op) : IsPVMIn (completePauliPOVM a₀ M).op := by
  rw [show (completePauliPOVM a₀ M).op = _ from funext (POVMIn.map_op _ M)]
  exact hM.coarse _

theorem completePauliPOVM_mats (a₀ a : PA) (M : POVMIn (ParsedAnswer V A PA) R) :
    (completePauliPOVM a₀ M).op a =
      ∑ b ∈ univ.filter (fun b => completePauliAnswer a₀ b = a), M.op b :=
  POVMIn.map_op _ _ _

/-- Only the selected completion answer changes its operator. -/
theorem completePauliPOVM_mats_of_ne (a₀ a : PA) (ha : a ≠ a₀)
    (M : POVMIn (ParsedAnswer V A PA) R) :
    (completePauliPOVM a₀ M).op a = M.op (.pauli a) := by
  rw [completePauliPOVM_mats]
  have hs : univ.filter (fun b : ParsedAnswer V A PA => completePauliAnswer a₀ b = a) =
      {.pauli a} := by
    ext b
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    cases b <;> simp [completePauliAnswer, Ne.symm ha]
  rw [hs, sum_singleton]

end Completion

namespace TypedEstimates
variable {T F ι κ A PA : Type*}
  [Fintype T] [DecidableEq T] [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [Fintype PA] [DecidableEq PA] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

theorem check_pauli_completed (L : Bool → CL.CLFun F ι ℓ) (X Z p q : T)
    (project : PA → ι → F) (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : T → T → PA → PA → Bool) (a₀ b₀ : PA)
    (a b : ParsedAnswer (ι → F) A PA)
    (h : TypedPredicate.check L X Z project D DP (.inl p) (.inl q) a b = true) :
    DP p q (completePauliAnswer a₀ a) (completePauliAnswer b₀ b) = true := by
  cases a <;> cases b <;>
    simp only [TypedPredicate.check, TypedPredicate.fits, Bool.false_and,
      Bool.and_false, Bool.false_eq_true] at h
  simp only [Bool.true_and, Bool.and_true, TypedPredicate.directed,
    Bool.and_eq_true] at h
  exact h.2

/-- Completion can only improve the conditional Pauli success probability. -/
theorem completed_pauli_condFail_le (E : T → T → Bool) (X Z : T)
    (P : T → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (project : PA → ι → F) (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : T → T → (κ → ZMod 2) → (κ → ZMod 2) → PA → PA → Bool)
    (GP : Game (CL.Detyping.Question T κ) (CL.Detyping.Question T κ) PA PA)
    (hDP : ∀ x y a b, GP.D x y a b = DP x.1 y.1 x.2 y.2 a b)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ)
    (MA : CL.Detyping.Question (QuestionType T ℓ) κ → POVMIn (ParsedAnswer (ι → F) A PA) 𝒜)
    (MB : CL.Detyping.Question (QuestionType T ℓ) κ → POVMIn (ParsedAnswer (ι → F) A PA) ℬ)
    (a₀ b₀ : PA) (x y : CL.Detyping.Question T κ) :
    Ψ.condFail GP (fun x => completePauliPOVM a₀ (MA (.inl x.1, x.2)))
      (fun y => completePauliPOVM b₀ (MB (.inl y.1, y.2))) x y ≤
    Ψ.condFail (parsedGame E X Z P L project D DP) MA MB (.inl x.1,x.2) (.inl y.1,y.2) := by
  unfold BipartiteModel.condFail
  apply sub_le_sub_left
  unfold BipartiteModel.condWin completePauliPOVM
  rw [Ψ.sum_weight_bornProb_map]
  refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
  have hn := Ψ.bornProb_nonneg ((MA (.inl x.1,x.2)).op_nonneg a)
    ((MB (.inl y.1,y.2)).op_nonneg b)
  by_cases h : (parsedGame E X Z P L project D DP).D (.inl x.1,x.2) (.inl y.1,y.2) a b = true
  · have hp := check_pauli_completed L X Z x.1 y.1 project D
      (fun p q => DP p q x.2 y.2) a₀ b₀ a b h
    rw [hDP, if_pos h, if_pos hp]
  · rw [if_neg h, zero_mul]
    exact mul_nonneg (by split_ifs <;> norm_num) hn

/-- The full uniform type graph bounds the seed-averaged failure on each
individual edge, without requiring injectivity of the question maps. -/
theorem typed_edge_mean_failure_le {B : Type*} [Fintype B]
    (E : T → T → Bool) (X Z : T) (P : T → CL.CLFun (ZMod 2) κ 3)
    (D : CL.Detyping.Question (QuestionType T ℓ) κ →
      CL.Detyping.Question (QuestionType T ℓ) κ → A → B → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType T ℓ) κ → POVMIn A 𝒜)
    (MB : CL.Detyping.Question (QuestionType T ℓ) κ → POVMIn B ℬ)
    {ε : ℝ} (hf : 1 - Ψ.povmValue (TypedPresentation.game E X Z ℓ P D) MA MB ≤ ε)
    (p q : QuestionType T ℓ) (hpq : TypeGraph.Adj E X Z p q) :
    (∑ z : κ → ZMod 2, Ψ.condFail (TypedPresentation.game E X Z ℓ P D) MA MB
      (p, (TypedPresentation.family P p).eval z)
      (q, (TypedPresentation.family P q).eval z)) / Fintype.card (κ → ZMod 2) ≤
      (TypeGraph.edges E X Z ℓ).card * ε := by
  let G := TypedPresentation.game E X Z ℓ P D
  let f (e : CL.Detyping.Edge (TypeGraph.Adj (ℓ := ℓ) E X Z)) : ℝ :=
    ∑ z : κ → ZMod 2, Ψ.condFail G MA MB
      (e.val.1, (TypedPresentation.family P e.val.1).eval z)
      (e.val.2, (TypedPresentation.family P e.val.2).eval z)
  let e : CL.Detyping.Edge (TypeGraph.Adj (ℓ := ℓ) E X Z) :=
    ⟨(p,q), mem_filter.mpr ⟨mem_univ _, hpq⟩⟩
  have hfn (e : CL.Detyping.Edge (TypeGraph.Adj (ℓ := ℓ) E X Z)) : 0 ≤ f e := by
    unfold f
    exact Finset.sum_nonneg fun z _ =>
      Ψ.condFail_nonneg (G := G) (MA := MA) (MB := MB) hΨ _ _
  have he : f e ≤ ∑ e, f e :=
    Finset.single_le_sum (f := f) (fun e _ => hfn e) (mem_univ e)
  have hh : (∑ e, f e) /
      ((TypeGraph.edges E X Z ℓ).card * (Fintype.card (κ → ZMod 2) : ℝ)) ≤ ε := by
    have hh := hf
    rw [Ψ.one_sub_povmValue_eq] at hh
    change (∑ x, ∑ y, SampledGame.dist
      (CL.Detyping.typedQuestion (E := TypeGraph.Adj (ℓ := ℓ) E X Z)
        (fun _ => TypedPresentation.family P) false)
      (CL.Detyping.typedQuestion (E := TypeGraph.Adj (ℓ := ℓ) E X Z)
        (fun _ => TypedPresentation.family P) true) x y *
        Ψ.condFail G MA MB x y) ≤ ε at hh
    rw [SampledGame.sum_dist_mul] at hh
    simpa only [Fintype.sum_prod_type, Fintype.card_prod, Fintype.card_coe,
      Nat.cast_mul, CL.Detyping.typedQuestion, Bool.false_eq_true, ↓reduceIte,
      TypeGraph.edges, f] using hh
  have hc : (0 : ℝ) < Fintype.card (κ → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have hE : (0 : ℝ) < (TypeGraph.edges E X Z ℓ).card := by
    exact_mod_cast (TypeGraph.edges_nonempty E X Z ℓ).card_pos
  have hh' := (div_le_iff₀ (mul_pos hE hc)).mp hh
  apply (div_le_iff₀ hc).mpr
  change f e ≤ _
  calc f e ≤ ∑ e, f e := he
    _ ≤ ε * ((TypeGraph.edges E X Z ℓ).card * (Fintype.card (κ → ZMod 2) : ℝ)) := hh'
    _ = _ := by ring

end TypedEstimates
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.ValidOutcomeError -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Recovering all outcomes from valid-outcome extraction estimates

Pauli extraction sums only the valid full-register answers. The actual
introspection induction also retains every malformed answer. Positivity
and the submeasurement mass estimate extend the former guarantee to the
whole mapped alphabet, without an answer-cardinality factor or a premise
that malformed effects vanish.

Stated for a state model, with positivity on the represented operators, and for a local isometry
of bipartite models (Phase 4 of `planning/mipco-track.md`).
-/

noncomputable section
namespace MIPRE.Introspection
open Finset Classical
set_option linter.unusedSectionVars false

section State

variable {𝒞 : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (Ψ : StateModel 𝒞)
  {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- Extending a positive submeasurement inside another submeasurement
costs at most the missing mass. Normalization of the extension is not needed. -/
theorem submeasurement_extension_mass (hΨ : ‖Ψ.ψ‖ = 1)
    (M C : A → 𝒞) (hM : ∀ a, 0 ≤ Ψ.π (M a)) (hC : ∀ a, 0 ≤ Ψ.π (C a))
    (hCsum : ∑ a, Ψ.π (C a) ≤ 1) (hMC : ∀ a, Ψ.π (M a) ≤ Ψ.π (C a)) :
    (∑ a, Ψ.snorm (M a - C a) ^ 2) ≤ 1 - ∑ a, Ψ.qform (M a) := by
  have hdiff a : 0 ≤ Ψ.π (C a - M a) := by rw [map_sub]; exact sub_nonneg.mpr (hMC a)
  have hdiff1 a : Ψ.π (C a - M a) ≤ 1 := by
    rw [map_sub]
    exact (sub_le_self _ (hM a)).trans
      ((single_le_sum (fun b _ => hC b) (mem_univ a)).trans hCsum)
  have hterm a : Ψ.snorm (M a - C a) ^ 2 ≤ Ψ.qform (C a - M a) := by
    rw [Ψ.snorm_sub_comm]
    exact Ψ.snorm_sq_le_qform (hdiff a) (hdiff1 a)
  have hs := sum_le_sum fun a (_ : a ∈ univ) => hterm a
  simp_rw [Ψ.qform_sub] at hs
  rw [sum_sub_distrib] at hs
  have hc : ∑ a, Ψ.qform (C a) ≤ 1 := by
    calc ∑ a, Ψ.qform (C a) = Op.qform Ψ.ψ (∑ a, Ψ.π (C a)) := by rw [Op.qform_sum]; rfl
      _ ≤ Op.qform Ψ.ψ 1 := Op.qform_mono _ hCsum
      _ = 1 := Op.qform_one _ hΨ
  linarith

/-- A nearby positive submeasurement may be extended arbitrarily inside
the identity with the same dimension-independent completion bound. -/
theorem submeasurement_extension_dist (hΨ : ‖Ψ.ψ‖ = 1)
    (P M C : A → 𝒞) (hP : IsPVMIn P)
    (hM : ∀ a, 0 ≤ Ψ.π (M a)) (hC : ∀ a, 0 ≤ Ψ.π (C a))
    (hCsum : ∑ a, Ψ.π (C a) ≤ 1) (hMC : ∀ a, Ψ.π (M a) ≤ Ψ.π (C a))
    {δ : ℝ} (hclose : ∑ a, Ψ.snorm (P a - M a) ^ 2 ≤ δ) :
    (∑ a, Ψ.snorm (P a - C a) ^ 2) ≤ 2 * δ + 4 * Real.sqrt δ := by
  have hMsum : ∑ a, Ψ.π (M a) ≤ 1 := (sum_le_sum fun a _ => hMC a).trans hCsum
  have hmass := Ψ.qform_sum_ge_of_close hΨ hP hM hMsum hclose
  have hfill := submeasurement_extension_mass Ψ hΨ M C hM hC hCsum hMC
  have htri := Ψ.sum_snorm_sq_triangle univ P M C
  linarith

/-- Closeness on one correctly labelled raw answer for each valid outcome
controls the complete coarse measurement, including all malformed answers.
The ideal measurement has zero effect at the explicit malformed outcome. -/
theorem valid_outcome_error_le (hΨ : ‖Ψ.ψ‖ = 1)
    (M : B → 𝒞) (hM : ∀ b, 0 ≤ Ψ.π (M b)) (hMsum : ∑ b, Ψ.π (M b) ≤ 1)
    (f : B → Option A) (v : A → B) (hv : ∀ a, f (v a) = some a)
    (P : Option A → 𝒞) (hP : IsPVMIn P) (hPnone : P none = 0)
    {δ : ℝ} (hclose : ∑ a, Ψ.snorm (M (v a) - P (some a)) ^ 2 ≤ δ) :
    (∑ a, Ψ.snorm (fibSumIn M f a - P a) ^ 2) ≤ 2 * δ + 4 * Real.sqrt δ := by
  let Q : Option A → 𝒞 := fun a => a.elim 0 (fun a => M (v a))
  have hQ a : 0 ≤ Ψ.π (Q a) := by
    cases a <;> simp only [Q, Option.elim_none, Option.elim_some, map_zero]
    exacts [le_refl _, hM _]
  have hCpi a : Ψ.π (fibSumIn M f a) = ∑ b ∈ univ.filter (fun b => f b = a), Ψ.π (M b) := by
    rw [fibSumIn, map_sum]
  have hC a : 0 ≤ Ψ.π (fibSumIn M f a) := by
    rw [hCpi]
    exact sum_nonneg fun b _ => hM b
  have hCsum : ∑ a, Ψ.π (fibSumIn M f a) ≤ 1 := by
    have he : (∑ a, Ψ.π (fibSumIn M f a)) = ∑ b, Ψ.π (M b) := by
      simp only [hCpi, sum_filter]
      rw [sum_comm]
      simp
    rw [he]
    exact hMsum
  have hQC a : Ψ.π (Q a) ≤ Ψ.π (fibSumIn M f a) := by
    cases a with
    | none => simpa only [Q, Option.elim_none, map_zero] using hC none
    | some a =>
      rw [hCpi]
      exact single_le_sum (fun b _ => hM b) (by simp [hv a])
  have hc : ∑ a, Ψ.snorm (P a - Q a) ^ 2 ≤ δ := by
    simpa only [Fintype.sum_option, Q, Option.elim_none, Option.elim_some,
      hPnone, sub_self, Ψ.snorm_zero, zero_pow (by decide : 2 ≠ 0), zero_add,
      Ψ.snorm_sub_comm] using hclose
  have h := submeasurement_extension_dist Ψ hΨ P Q (fibSumIn M f) hP hQ hC hCsum hQC hc
  simpa only [Ψ.snorm_sub_comm] using h

end State

section Isometric

variable {𝒞 𝒜 ℬ 𝒞' 𝒜' ℬ' : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [Ring 𝒞'] [StarRing 𝒞'] [Algebra ℂ 𝒞']
  [Ring 𝒜'] [StarRing 𝒜'] [Algebra ℂ 𝒜'] [Ring ℬ'] [StarRing ℬ'] [Algebra ℂ ℬ']
  [PartialOrder 𝒜] [StarOrderedRing 𝒜] [PartialOrder 𝒜'] [StarOrderedRing 𝒜']
  {M : BipartiteModel 𝒞 𝒜 ℬ} {M' : BipartiteModel 𝒞' 𝒜' ℬ'}
  (Φ : BipartiteModel.LocalIsometry M M')
  {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The image of the unit is represented below the identity. -/
theorem π_πA_ΦA_one_le : M'.π (M'.πA (Φ.ΦA 1)) ≤ 1 := by
  have h : (0 : 𝒜') ≤ 1 - Φ.ΦA 1 := by
    have he : 1 - Φ.ΦA 1 = star (1 - Φ.ΦA 1) * (1 - Φ.ΦA 1) := by
      rw [Φ.star_compl_ΦA_one, Φ.compl_ΦA_one_mul_self]
    rw [he]
    exact star_mul_self_nonneg _
  have h' := M'.π_πA_nonneg h
  rwa [map_sub, map_sub, map_one, map_one, sub_nonneg] at h'

/-- Valid raw-answer estimates for an isometric image imply the complete
mapped estimate on Alice, including the explicit malformed outcome. -/
theorem isometric_valid_outcome_alice_error_le (hM' : ‖M'.ψ‖ = 1) (N : POVMIn B 𝒜)
    (f : B → Option A) (v : A → B) (hv : ∀ a, f (v a) = some a)
    (P : Option A → 𝒜') (hP : IsPVMIn P) (hPnone : P none = 0)
    {δ : ℝ} (hclose : ∑ a, M'.snorm (M'.πA (Φ.ΦA (N.op (v a)) - P (some a))) ^ 2 ≤ δ) :
    (∑ a, M'.snorm (M'.πA (Φ.ΦA ((N.map f).op a) - P a)) ^ 2) ≤ 2 * δ + 4 * Real.sqrt δ := by
  have hm b : 0 ≤ M'.π (M'.πA (Φ.ΦA (N.op b))) := M'.π_πA_nonneg (map_nonneg Φ.ΦA (N.op_nonneg b))
  have hs : ∑ b, M'.π (M'.πA (Φ.ΦA (N.op b))) ≤ 1 := by
    rw [← map_sum, ← map_sum, ← map_sum, N.sum_op]
    exact π_πA_ΦA_one_le Φ
  have h := valid_outcome_error_le M'.toStateModel hM' _ hm hs f v hv (fun a => M'.πA (P a))
    (hP.map M'.πA) (by rw [hPnone, map_zero]) (by simpa only [map_sub] using hclose)
  have he a : fibSumIn (fun b => M'.πA (Φ.ΦA (N.op b))) f a = M'.πA (Φ.ΦA ((N.map f).op a)) := by
    rw [POVMIn.map_op, map_sum, map_sum]
    rfl
  simpa only [he, ← map_sub] using h

/-- The corresponding full-outcome estimate on Bob. -/
theorem isometric_valid_outcome_bob_error_le [PartialOrder ℬ] [StarOrderedRing ℬ]
    [PartialOrder ℬ'] [StarOrderedRing ℬ'] (hM' : ‖M'.ψ‖ = 1) (N : POVMIn B ℬ)
    (f : B → Option A) (v : A → B) (hv : ∀ a, f (v a) = some a)
    (P : Option A → ℬ') (hP : IsPVMIn P) (hPnone : P none = 0)
    {δ : ℝ} (hclose : ∑ a, M'.snorm (M'.πB (Φ.ΦB (N.op (v a)) - P (some a))) ^ 2 ≤ δ) :
    (∑ a, M'.snorm (M'.πB (Φ.ΦB ((N.map f).op a) - P a)) ^ 2) ≤ 2 * δ + 4 * Real.sqrt δ :=
  isometric_valid_outcome_alice_error_le Φ.swap hM' N f v hv P hP hPnone hclose

end Isometric
end MIPRE.Introspection
end

end

/- MIPRE.Foundations.Introspection.SourceReindex -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Source-game transport along a concrete coordinate bijection

The value comparison is stated in a value model (Phase 4 of `planning/mipco-track.md`): the
reindexed source game is related to the original one by the coordinate bijection on the
questions, so the two have the same value in every value model (`quantumValue_eq`, through
`ValueModel.eq_of_equiv`); the quantum-value statement is its instance at `ValueModel.tensor`.
-/

noncomputable section
namespace MIPRE.Introspection.SourceReindex
open Finset CL Classical
set_option linter.unusedSectionVars false

section Reindex

variable {F ι κ A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
  (e : ι ≃ κ) (L : Bool → CLFun F ι ℓ)
  (D : (ι → F) → (ι → F) → A → A → Bool)

def family (w : Bool) : CLFun F κ ℓ := (L w).reindex e
def decider (x y : κ → F) : A → A → Bool :=
  D ((reindexEquiv e).symm x) ((reindexEquiv e).symm y)

theorem exactlyOn (hL : ∀ w, (L w).ExactlyOn univ) (w : Bool) :
    (family e L w).ExactlyOn univ := by
  simpa only [family, Finset.map_univ_equiv] using (hL w).reindex e

theorem game_mu (x y : κ → F) :
    (Honest.sourceGame (family e L) (decider e D)).μ x y =
      (Honest.sourceGame L D).μ ((reindexEquiv e).symm x) ((reindexEquiv e).symm y) := by
  change SampledGame.dist _ _ _ _ = SampledGame.dist _ _ _ _
  unfold SampledGame.dist
  rw [← Fintype.card_congr (reindexEquiv (F := F) e).toEquiv]
  congr 1
  refine Fintype.sum_equiv (reindexEquiv e).symm.toEquiv _ _ fun z => ?_
  simp only [family, CLFun.eval_reindex', Prod.mk.injEq, LinearEquiv.coe_toEquiv]
  simp only [LinearEquiv.eq_symm_apply]

abbrev strategy (R : SyncStrategy (Honest.sourceGame L D).doubled) :
    SyncStrategy (Honest.sourceGame (family e L) (decider e D)).doubled :=
  R.relabel _ ((Equiv.refl Bool).prodCongr (reindexEquiv e).symm.toEquiv) (.refl _)

theorem strategy_isPCC (R : SyncStrategy (Honest.sourceGame L D).doubled) (hR : R.IsPCC) :
    (strategy e L D R).IsPCC := by
  apply SyncStrategy.isPCC_relabel hR
  intro x y
  simp only [Game.doubled_μ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, game_mu,
    LinearEquiv.coe_toEquiv]

theorem strategy_value (R : SyncStrategy (Honest.sourceGame L D).doubled) :
    (strategy e L D R).value = R.value := by
  apply R.value_relabel _ ((Equiv.refl Bool).prodCongr (reindexEquiv e).symm.toEquiv) (.refl _)
  · intro x y
    simp only [Game.doubled_μ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply, game_mu,
      LinearEquiv.coe_toEquiv]
  · intro x y a b
    rfl

@[simp] theorem strategy_dimension (R : SyncStrategy (Honest.sourceGame L D).doubled) :
    (strategy e L D R).d = R.d := rfl

end Reindex

section Value

variable {F ι κ A : Type} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype A] [DecidableEq A] {ℓ : ℕ}
  (ω : ValueModel) (e : ι ≃ κ) (L : Bool → CLFun F ι ℓ)
  (D : (ι → F) → (ι → F) → A → A → Bool)

/-- The reindexed source game has the value of the original one, in every value model: the
coordinate bijection carries its question law and decision predicate onto the original ones. -/
theorem quantumValue_eq :
    ω.val (Honest.sourceGame (family e L) (decider e D)) = ω.val (Honest.sourceGame L D) :=
  ω.eq_of_equiv _ _ (reindexEquiv e).symm.toEquiv (reindexEquiv e).symm.toEquiv
    (.refl _) (.refl _) (game_mu e L D) (fun _ _ _ _ => rfl)

end Value

end MIPRE.Introspection.SourceReindex
end

end


