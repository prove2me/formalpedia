-- Prove2me | Definitions.hex_c4.hex_d9.Def_NCTBatch179
-- name    : NCTBatch179
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:39:51.294493+00:00
-- url     : https://prove2.me/theorems/c4d9bdf9-b368-5d6b-a437-fa6e0f1f39c4
-- title:
--   Explicit coordinates of the Pauli game
-- statement:
--   A restriction of the Pauli observables to the specified questions gives the measurements of the explicit finite game. Its tests compare the same correlations in the two descriptions.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Background/Introspection/ExplicitGame.lean
--   Companion modules in the same revision include MIPRE.Background.Introspection.PauliRestriction.

import Definitions.hex_49.hex_bf.Def_NCTBatch176
import Definitions.hex_b6.hex_f1.Def_NCTBatch144
import Definitions.hex_ed.hex_dc.Def_NCTBatch105
import Definitions.hex_7b.hex_30.Def_NCTSof12

/- MIPRE.Background.Introspection.PauliRestriction -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Actual Pauli strategies extracted by restricting introspection

The strategy is built on exactly the original finite registers and state.
Outer malformed answers are completed at fixed answers; the binary CL
strategy then pulls back to the actual QLD game along canonical encodings.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the strategies are projective
strategies of one model `Ξ`, and the restricted QLD strategy is a strategy of the same model, so
the state is unchanged by construction.
-/

noncomputable section
namespace MIPRE.Introspection.PauliRestriction
open Matrix Finset Classical
set_option linter.unusedSectionVars false

variable {F F₀ ι A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Field F₀] [Fintype F₀] [DecidableEq F₀]
  [Fintype ι] [DecidableEq ι] [Fintype A] {m t d ℓ : ℕ} [NeZero m]

def pauliCheck (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (p q : QLD.Ty) (x y : Fin ((3*m+3)*t) → ZMod 2) :
    QLD.Answer F m d → QLD.Answer F m d → Bool :=
  QLD.accepts hm (QLD.PauliCL.binaryQuestion b p x) (QLD.PauliCL.binaryQuestion b q y)

def fullGame (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
    (L : Bool → CL.CLFun F₀ ι ℓ) (project : QLD.Answer F m d → ι → F₀)
    (D : (ι → F₀) → (ι → F₀) → A → A → Bool) :=
  TypedEstimates.parsedGame QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.binaryPresentation hm b) L project D (pauliCheck hm b)

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {Ξ : BipartiteModel 𝒞 𝒜 ℬ}

variable (hm : m ∣ Fintype.card F) (b : Module.Basis (Fin t) (ZMod 2) F)
  (L : Bool → CL.CLFun F₀ ι ℓ) (project : QLD.Answer F m d → ι → F₀)
  (D : (ι → F₀) → (ι → F₀) → A → A → Bool)
  (S : Ξ.ProjStrat (fullGame hm b L project D))

def alice (a₀ : QLD.Answer F m d) (q : QLD.PauliCL.BinaryQuestion m t) :
    POVMIn (QLD.Answer F m d) 𝒜 :=
  completePauliPOVM a₀ (S.PA (.inl q.1,q.2))

def bob (b₀ : QLD.Answer F m d) (q : QLD.PauliCL.BinaryQuestion m t) :
    POVMIn (QLD.Answer F m d) ℬ :=
  completePauliPOVM b₀ (S.PB (.inl q.1,q.2))

theorem alice_isPVM (a₀ : QLD.Answer F m d) (q : QLD.PauliCL.BinaryQuestion m t) :
    IsPVMIn (alice hm b L project D S a₀ q).op :=
  completePauliPOVM_isPVM _ _ (S.projA _)

theorem bob_isPVM (b₀ : QLD.Answer F m d) (q : QLD.PauliCL.BinaryQuestion m t) :
    IsPVMIn (bob hm b L project D S b₀ q).op :=
  completePauliPOVM_isPVM _ _ (S.projB _)

/-- Restriction and answer completion preserve the actual original state. -/
def binaryStrategy (a₀ b₀ : QLD.Answer F m d) :
    Ξ.ProjStrat (QLD.PauliCL.binaryGame (d := d) hm b) where
  PA := alice hm b L project D S a₀
  PB := bob hm b L project D S b₀
  projA := alice_isPVM hm b L project D S a₀
  projB := bob_isPVM hm b L project D S b₀
  ψ_unit := S.ψ_unit

theorem binaryStrategy_failAt_le (a₀ b₀ : QLD.Answer F m d)
    (x y : QLD.PauliCL.BinaryQuestion m t) :
    Ξ.condFail (QLD.PauliCL.binaryGame (d := d) hm b)
        (binaryStrategy hm b L project D S a₀ b₀).PA
        (binaryStrategy hm b L project D S a₀ b₀).PB x y ≤
      Ξ.condFail (fullGame hm b L project D) S.PA S.PB (.inl x.1,x.2) (.inl y.1,y.2) :=
  TypedEstimates.completed_pauli_condFail_le QLD.adj (.pauli .X) (.pauli .Z)
    (QLD.PauliCL.binaryPresentation hm b) L project D (pauliCheck hm b)
    (QLD.PauliCL.binaryGame hm b) (fun _ _ _ _ => rfl) Ξ
    (fun q => S.PA q) (fun q => S.PB q) a₀ b₀ x y

/-- The full ordered-edge count is a uniform soundness factor for restriction. -/
theorem binaryStrategy_failure_le (a₀ b₀ : QLD.Answer F m d) {ε : ℝ}
    (hS : 1 - S.value ≤ ε) :
    1 - (binaryStrategy hm b L project D S a₀ b₀).value ≤
      (TypeGraph.edges QLD.adj (.pauli .X) (.pauli .Z) ℓ).card * ε := by
  let R := binaryStrategy hm b L project D S a₀ b₀
  let G := QLD.PauliCL.binaryGame (d := d) hm b
  let n : ℝ := Fintype.card (Fin ((3*m+3)*t) → ZMod 2)
  let c : ℝ := (TypeGraph.edges QLD.adj (.pauli .X) (.pauli .Z) ℓ).card * ε
  have hn : 0 < n := by dsimp [n]; exact_mod_cast Fintype.card_pos
  let : Nonempty QLD.TyEdge := ⟨⟨(.pair,.pair), by decide⟩⟩
  have he : (0 : ℝ) < Fintype.card QLD.TyEdge := by exact_mod_cast Fintype.card_pos
  have havg (e : QLD.TyEdge) :
      (∑ z : Fin ((3*m+3)*t) → ZMod 2,
        Ξ.condFail G R.PA R.PB
          (e.val.1, (QLD.PauliCL.binaryPresentation hm b e.val.1).eval z)
          (e.val.2, (QLD.PauliCL.binaryPresentation hm b e.val.2).eval z)) / n ≤ c := by
    have hedge : TypeGraph.Adj (ℓ := ℓ) QLD.adj (.pauli .X) (.pauli .Z)
        (.inl e.val.1) (.inl e.val.2) := by
      change TypeGraph.adj _ _ _ _ _ = true
      rw [TypeGraph.adj_pauli QLD.adj _ _ QLD.adj_symm QLD.adj_self]
      exact e.property
    have hf := TypedEstimates.typed_edge_mean_failure_le QLD.adj (.pauli .X) (.pauli .Z)
      (QLD.PauliCL.binaryPresentation hm b)
      (TypedEstimates.questionCheck L (.pauli .X) (.pauli .Z) project D (pauliCheck hm b))
      Ξ S.ψ_unit (fun q => S.PA q) (fun q => S.PB q)
      (by simpa only [BipartiteModel.ProjStrat.value, fullGame,
        TypedEstimates.parsedGame] using hS)
      (.inl e.val.1) (.inl e.val.2) hedge
    apply le_trans (div_le_div_of_nonneg_right (Finset.sum_le_sum (fun z _ =>
      binaryStrategy_failAt_le hm b L project D S a₀ b₀ _ _)) hn.le)
    exact hf
  have hs := Finset.sum_le_sum (fun e (_ : e ∈ (univ : Finset QLD.TyEdge)) => havg e)
  have hform : 1 - R.value =
      (∑ e : QLD.TyEdge, (∑ z : Fin ((3*m+3)*t) → ZMod 2,
        Ξ.condFail G R.PA R.PB
          (e.val.1, (QLD.PauliCL.binaryPresentation hm b e.val.1).eval z)
          (e.val.2, (QLD.PauliCL.binaryPresentation hm b e.val.2).eval z)) / n) /
        Fintype.card QLD.TyEdge := by
    rw [BipartiteModel.ProjStrat.value, Ξ.one_sub_povmValue_eq]
    change (∑ x, ∑ y, SampledGame.dist (QLD.PauliCL.binaryQuery hm b false)
      (QLD.PauliCL.binaryQuery hm b true) x y * Ξ.condFail G R.PA R.PB x y) = _
    rw [SampledGame.sum_dist_mul]
    simp only [Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
      QLD.PauliCL.binaryQuery, Bool.false_eq_true, ↓reduceIte, ← Finset.sum_div, div_div, n]
    congr 1
    ring
  rw [hform]
  calc _ ≤ (∑ _ : QLD.TyEdge, c) / Fintype.card QLD.TyEdge :=
      div_le_div_of_nonneg_right hs he.le
    _ = c := by simp [he.ne']

/-- The actual QLD strategy obtained by canonical question pullback. -/
def strategy (a₀ b₀ : QLD.Answer F m d) : Ξ.ProjStrat (QLD.qldGame (d := d) hm) :=
  QLD.PauliCL.pullbackStrategy hm b (binaryStrategy hm b L project D S a₀ b₀)

theorem strategy_failure_le (a₀ b₀ : QLD.Answer F m d) {ε : ℝ} (hS : 1 - S.value ≤ ε) :
    1 - (strategy hm b L project D S a₀ b₀).value ≤
      (TypeGraph.edges QLD.adj (.pauli .X) (.pauli .Z) ℓ).card * ε := by
  rw [strategy, QLD.PauliCL.pullbackStrategy_value]
  exact binaryStrategy_failure_le hm b L project D S a₀ b₀ hS

theorem strategy_pauli_A (a₀ b₀ : QLD.Answer F m d) (W : QLD.Bas) :
    (strategy hm b L project D S a₀ b₀).PA (.pauli W) =
      completePauliPOVM a₀ (S.PA (QuestionType.pauli (.pauli W),0)) :=
  QLD.PauliCL.pullbackStrategy_pauli_A hm b (binaryStrategy hm b L project D S a₀ b₀) W

theorem strategy_pauli_B (a₀ b₀ : QLD.Answer F m d) (W : QLD.Bas) :
    (strategy hm b L project D S a₀ b₀).PB (.pauli W) =
      completePauliPOVM b₀ (S.PB (QuestionType.pauli (.pauli W),0)) :=
  QLD.PauliCL.pullbackStrategy_pauli_B hm b (binaryStrategy hm b L project D S a₀ b₀) W

/-- Choosing a scalar completion answer leaves every genuine Pauli answer
operator exactly unchanged, even when malformed outer answers have mass. -/
theorem strategy_pauliAns_A (W : QLD.Bas) (a : (Fin m → Bool) → F) :
    ((strategy hm b L project D S (.val 0) (.val 0)).PA (.pauli W)).op (.pauliAns a) =
      (S.PA (QuestionType.pauli (.pauli W),0)).op (.pauli (.pauliAns a)) := by
  rw [strategy_pauli_A, completePauliPOVM_mats_of_ne _ _ (by intro h; cases h)]

theorem strategy_pauliAns_B (W : QLD.Bas) (a : (Fin m → Bool) → F) :
    ((strategy hm b L project D S (.val 0) (.val 0)).PB (.pauli W)).op (.pauliAns a) =
      (S.PB (QuestionType.pauli (.pauli W),0)).op (.pauli (.pauliAns a)) := by
  rw [strategy_pauli_B, completePauliPOVM_mats_of_ne _ _ (by intro h; cases h)]

end MIPRE.Introspection.PauliRestriction
end

end

/- MIPRE.Background.Introspection.ExplicitGame -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Full typed introspection under an explicit Pauli seed enumeration

The equivalence acts on all raw questions, preserves the type, and fixes the
auxiliary questions and both distinguished Pauli measurements. A permutation
of the common random content proves equality of the full question-pair law,
including mixed Pauli/auxiliary edges. The parsed predicate is intertwined on
every question and every answer, including malformed answers and loops.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the soundness transports
`toLegacy` relabels a projective strategy of one model `M` along the question
equivalence (`BipartiteModel.ProjStrat.relabel`), so the transported strategy lives in the same
model and the state is unchanged by construction. The Pauli lemmas are equalities of POVMs. The
completeness transports (`pccToExplicit*`) stay on synchronous matrix strategies.
-/

noncomputable section
namespace MIPRE.Introspection.ExplicitGame
open Finset Classical
open QLD.PauliCL
open QLD.PauliCL.ExplicitSeed
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 60000

variable {F F₀ ι A : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Algebra (ZMod 2) F] [Field F₀] [Fintype F₀] [DecidableEq F₀]
  [Fintype ι] [DecidableEq ι] [Fintype A] {m t d ℓ : ℕ} [NeZero m]

/-- Raw questions consist of an introspection type and its full binary content. -/
abbrev Question (m t ℓ : ℕ) :=
  CL.Detyping.Question (QuestionType QLD.Ty ℓ) (Fin ((3*m+3)*t))

/-- Change only the Pauli contents whose decoding retains the seed. -/
def contentPermutation (π : F ≃ F) (b : Module.Basis (Fin t) (ZMod 2) F) :
    QuestionType QLD.Ty ℓ →
      ((Fin ((3*m+3)*t) → ZMod 2) ≃ (Fin ((3*m+3)*t) → ZMod 2))
  | .inl p => binaryOutputPermutation π b p
  | .inr _ => Equiv.refl _

/-- A total equivalence of full raw typed questions, not only sampled outputs. -/
def questionEquiv (π : F ≃ F) (b : Module.Basis (Fin t) (ZMod 2) F) :
    Question m t ℓ ≃ Question m t ℓ where
  toFun q := (q.1, contentPermutation π b q.1 q.2)
  invFun q := (q.1, (contentPermutation π b q.1).symm q.2)
  left_inv q := by simp
  right_inv q := by simp

/-- The question equivalence fixes every auxiliary question. -/
@[simp] theorem questionEquiv_aux (π : F ≃ F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (u : AuxType ℓ) (w : Bool)
    (x : Fin ((3*m+3)*t) → ZMod 2) :
    questionEquiv π b (.inr (u,w),x) = (.inr (u,w),x) := rfl

/-- The question equivalence fixes both distinguished Pauli questions. -/
@[simp] theorem questionEquiv_pauli (π : F ≃ F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (W : QLD.Bas)
    (x : Fin ((3*m+3)*t) → ZMod 2) :
    questionEquiv (ℓ := ℓ) π b (.inl (.pauli W),x) = (.inl (.pauli W),x) := by
  simp [questionEquiv, contentPermutation]

/-- The inverse equivalence also fixes both distinguished Pauli questions. -/
@[simp] theorem questionEquiv_symm_pauli (π : F ≃ F)
    (b : Module.Basis (Fin t) (ZMod 2) F) (W : QLD.Bas)
    (x : Fin ((3*m+3)*t) → ZMod 2) :
    (questionEquiv (ℓ := ℓ) π b).symm (.inl (.pauli W),x) = (.inl (.pauli W),x) :=
  (Equiv.symm_apply_eq _).mpr (questionEquiv_pauli π b W x).symm

/-- The Pauli decision predicate with the explicit seed decoder. -/
def pauliCheck (hm : m ∣ Fintype.card F) (π : F ≃ F)
    (b : Module.Basis (Fin t) (ZMod 2) F)
    (p q : QLD.Ty) (x y : Fin ((3*m+3)*t) → ZMod 2) :
    QLD.Answer F m d → QLD.Answer F m d → Bool :=
  QLD.accepts hm (binaryDecode π b p x) (binaryDecode π b q y)

/-- The actual explicit-selector typed game, with the same source predicate. -/
def game (hm : m ∣ Fintype.card F) (χ : F → Fin m) (π : F ≃ F)
    (b : Module.Basis (Fin t) (ZMod 2) F)
    (L : Bool → CL.CLFun F₀ ι ℓ) (project : QLD.Answer F m d → ι → F₀)
    (D : (ι → F₀) → (ι → F₀) → A → A → Bool) :
    Game (Question m t ℓ) (Question m t ℓ)
      (ParsedAnswer (ι → F₀) A (QLD.Answer F m d))
      (ParsedAnswer (ι → F₀) A (QLD.Answer F m d)) :=
  TypedEstimates.parsedGame QLD.adj (.pauli .X) (.pauli .Z)
    (ExplicitSeed.binaryPresentation χ b) L project D (pauliCheck hm π b)

variable (hm : m ∣ Fintype.card F) (χ : F → Fin m) (π : F ≃ F)
  (hχ : ∀ s, LIDT.CL.chi hm (π s) = χ s)
  (b : Module.Basis (Fin t) (ZMod 2) F)
  (L : Bool → CL.CLFun F₀ ι ℓ) (project : QLD.Answer F m d → ι → F₀)
  (D : (ι → F₀) → (ι → F₀) → A → A → Bool)

include hχ in
/-- The raw question equivalence intertwines every sampled typed question. -/
theorem questionEquiv_family (u : QuestionType QLD.Ty ℓ)
    (x : Fin ((3*m+3)*t) → ZMod 2) :
    questionEquiv π b (u,(TypedPresentation.family (ExplicitSeed.binaryPresentation χ b) u).eval x) =
      (u,(TypedPresentation.family (QLD.PauliCL.binaryPresentation hm b) u).eval
        (binarySeedPermutation π b x)) := by
  cases u with
  | inl p =>
    exact congrArg (fun y => (Sum.inl p,y))
      (binaryOutputPermutation_presentation hm χ π hχ b p x)
  | inr u => rcases u with ⟨u,w⟩; simp

/-- Simultaneous seed and output equivalences preserve the joint sampling law. -/
theorem dist_equiv {S X : Type*} [Fintype S] [Fintype X]
    (a b c d : S → X) (e : S ≃ S) (f : X ≃ X)
    (ha : ∀ s, f (a s) = c (e s)) (hb : ∀ s, f (b s) = d (e s)) (x y : X) :
    SampledGame.dist a b x y = SampledGame.dist c d (f x) (f y) := by
  unfold SampledGame.dist
  congr 1
  refine Fintype.sum_equiv e _ _ fun s => ?_
  rw [← ha, ← hb]
  simp only [Prod.mk.injEq, Equiv.apply_eq_iff_eq]

include hχ in
/-- Equality of the complete typed law, including every auxiliary and mixed edge. -/
theorem game_mu (q r : Question m t ℓ) :
    (game hm χ π b L project D).μ q r =
      (PauliRestriction.fullGame hm b L project D).μ
        (questionEquiv π b q) (questionEquiv π b r) := by
  apply dist_equiv _ _ _ _
    (Equiv.prodCongr (Equiv.refl _) (binarySeedPermutation π b)) (questionEquiv π b)
  · intro s
    exact questionEquiv_family hm χ π hχ b s.1.val.1 s.2
  · intro s
    exact questionEquiv_family hm χ π hχ b s.1.val.2 s.2

/-- Exact decision equality on all raw questions and all parsed answers. -/
theorem game_D (q r : Question m t ℓ)
    (a a' : ParsedAnswer (ι → F₀) A (QLD.Answer F m d)) :
    (game hm χ π b L project D).D q r a a' =
      (PauliRestriction.fullGame hm b L project D).D
        (questionEquiv π b q) (questionEquiv π b r) a a' := by
  rcases q with ⟨p,x⟩
  rcases r with ⟨s,y⟩
  change TypedPredicate.check L (.pauli .X) (.pauli .Z) project D
    (fun p s => pauliCheck hm π b p s x y) p s a a' =
    TypedPredicate.check L (.pauli .X) (.pauli .Z) project D
      (fun p' s' => PauliRestriction.pauliCheck hm b p' s'
        (contentPermutation π b p x) (contentPermutation π b s y)) p s a a'
  unfold TypedPredicate.check
  congr 3
  cases p <;> cases s <;> cases a <;> cases a' <;>
    simp only [pauliCheck, PauliRestriction.pauliCheck, contentPermutation,
      binaryQuestion_outputPermutation]

set_option backward.isDefEq.respectTransparency true

section Model
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ] {M : BipartiteModel 𝒞 𝒜 ℬ}

/-- Transport an explicit strategy back to the legacy full game, in the same model. -/
abbrev toLegacy (S : M.ProjStrat (game hm χ π b L project D)) :
    M.ProjStrat (PauliRestriction.fullGame hm b L project D) :=
  S.relabel _ (questionEquiv π b).symm (questionEquiv π b).symm (.refl _) (.refl _)

include hχ in
/-- Transport to the legacy game preserves the strategy value. -/
theorem toLegacy_value (S : M.ProjStrat (game hm χ π b L project D)) :
    (toLegacy hm χ π b L project D S).value = S.value := by
  apply S.value_relabel _ (questionEquiv π b).symm (questionEquiv π b).symm (.refl _) (.refl _)
  · intro q r
    simpa only [Equiv.apply_symm_apply, Equiv.refl_apply] using
      (game_mu hm χ π hχ b L project D ((questionEquiv π b).symm q)
        ((questionEquiv π b).symm r)).symm
  · intro q r a a'
    simpa only [Equiv.apply_symm_apply, Equiv.refl_apply] using
      (game_D hm χ π b L project D ((questionEquiv π b).symm q)
        ((questionEquiv π b).symm r) a a').symm

/-- The legacy transport keeps every measurement: relabelling along the identity of the answers
is the restriction to the relabelled questions (`POVMIn.map_id`). -/
theorem toLegacy_eq_restrict (S : M.ProjStrat (game hm χ π b L project D)) :
    toLegacy hm χ π b L project D S =
      S.restrict (PauliRestriction.fullGame hm b L project D) (questionEquiv π b).symm
        (questionEquiv π b).symm := by
  have hA : (toLegacy hm χ π b L project D S).PA =
      fun q => S.PA ((questionEquiv π b).symm q) :=
    funext fun _ => POVMIn.map_id _
  have hB : (toLegacy hm χ π b L project D S).PB =
      fun q => S.PB ((questionEquiv π b).symm q) :=
    funext fun _ => POVMIn.map_id _
  revert hA hB
  generalize toLegacy hm χ π b L project D S = T
  rcases T with ⟨PA, PB, _, _, _⟩
  rintro rfl rfl
  rfl

/-- Legacy transport preserves Alice's distinguished Pauli measurements. -/
theorem toLegacy_pauli_A (S : M.ProjStrat (game hm χ π b L project D)) (W : QLD.Bas) :
    (toLegacy hm χ π b L project D S).PA (.inl (.pauli W),0) = S.PA (.inl (.pauli W),0) := by
  rw [toLegacy_eq_restrict]
  show S.PA ((questionEquiv π b).symm (.inl (.pauli W),0)) = _
  rw [questionEquiv_symm_pauli]

/-- Legacy transport preserves Bob's distinguished Pauli measurements. -/
theorem toLegacy_pauli_B (S : M.ProjStrat (game hm χ π b L project D)) (W : QLD.Bas) :
    (toLegacy hm χ π b L project D S).PB (.inl (.pauli W),0) = S.PB (.inl (.pauli W),0) := by
  rw [toLegacy_eq_restrict]
  show S.PB ((questionEquiv π b).symm (.inl (.pauli W),0)) = _
  rw [questionEquiv_symm_pauli]

end Model

variable [DecidableEq A]

/-- The same relabeling on the doubled questions used by PCC completeness. -/
abbrev pccToExplicit (S : SyncStrategy (PauliRestriction.fullGame hm b L project D).doubled) :
    SyncStrategy (game hm χ π b L project D).doubled :=
  S.relabel _ (Equiv.prodCongr (.refl Bool) (questionEquiv π b)) (.refl _)

include hχ in
/-- Relabeling the doubled game preserves the PCC property. -/
theorem pccToExplicit_isPCC
    (S : SyncStrategy (PauliRestriction.fullGame hm b L project D).doubled) (hS : S.IsPCC) :
    (pccToExplicit hm χ π b L project D S).IsPCC := by
  apply SyncStrategy.isPCC_relabel hS
  intro q r
  simp only [Game.doubled_μ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    game_mu hm χ π hχ b L project D]

include hχ in
/-- Relabeling the doubled game preserves the strategy value. -/
theorem pccToExplicit_value
    (S : SyncStrategy (PauliRestriction.fullGame hm b L project D).doubled) :
    (pccToExplicit hm χ π b L project D S).value = S.value := by
  apply S.value_relabel _ (Equiv.prodCongr (.refl Bool) (questionEquiv π b)) (.refl _)
  · intro q r
    simp only [Game.doubled_μ, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      game_mu hm χ π hχ b L project D]
  · intro q r a a'
    simp only [Game.doubled_D, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
      game_D hm χ π b L project D]

end MIPRE.Introspection.ExplicitGame

end
end


