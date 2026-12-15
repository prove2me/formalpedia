-- Prove2me | Definitions.hex_0f.hex_a5.Def_NCTBatch063
-- name    : NCTBatch063
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:20:21.320831+00:00
-- url     : https://prove2.me/theorems/0fa56fb6-ea63-5a64-9963-3b2f837deee8
-- title:
--   Dilation of commuting strategies and perfect play
-- statement:
--   The measurement dilation preserves commutation between the two players. It permits projective strategies in the commuting model and transfers perfect play to the oracularized game.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/OracularComplete.lean
--   Companion modules in the same revision include MIPRE.Foundations.CommutingDilation.

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Definitions.hex_7b.hex_30.Def_NCTSof12
import Definitions.hex_eb.hex_62.Def_NCTBatch027
import Definitions.hex_65.hex_15.Def_NCTBatch024
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_69.hex_6a.Def_NCTBatch034

/- MIPRE.Foundations.CommutingDilation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# Projective commuting-operator strategies, by a commutation-preserving dilation

The first item of Phase 1 of `planning/mipco-track.md`: the commuting-operator value `ω_co` is
attained on **projective** commuting-operator strategies (`CommutingOperatorStrategy.IsProjective`),
those whose measurement operators are all orthogonal projections. This is the model the stage
analyses are to be generalized over (`reports/co-generalization-audit.md` §4, mechanism 2): they
use projectivity, while `ω_co` is defined with positive operator valued measures.

**The dilation.** For a strategy `S` and a question `x` of the first player, put `s a := √E^x_a`
(the continuous functional calculus square root, which commutes with everything commuting with
`E^x_a`, in particular with every `F^y_b`). The Naimark matrix of `s` at a fixed answer `a₀` is a
partial isometry, and its Halmos unitary `U` on `S.H ⊗ ℂ^(A ⊕ A)` turns the diagonal
projections onto the coordinates into a projection-valued measure `P_a = U* Q_a U`
(`MIPRE/Foundations/HalmosDilation.lean`). The dilated strategy `S.dilateLeft x a₀` lives on
`S.H ⊗ ℂ^(A ⊕ A)` with the state `ψ ⊗ e_{inl a₀}`; the first player measures `P_a` at `x`
and `E^{x'}_a ⊗ 1` at the other questions, the second measures `F^y_b ⊗ 1`. Then:

* `P_a` compresses to `E^x_a` at `ψ ⊗ e_{inl a₀}`, as an operator identity, and the embedding
  intertwines each `c ⊗ 1` with `c`, so the correlation is unchanged
  (`correlation_dilateLeft`);
* `P_a` commutes with every `F^y_b ⊗ 1`, since every entry of `U` does, so the dilation is again a
  commuting-operator strategy;
* the amplification `c ↦ c ⊗ 1` is a `⋆`-homomorphism, so every question that was projective
  stays projective, and `x` becomes projective.

The second player's questions are dilated the same way with the players exchanged
(`CommutingOperatorStrategy.swap`, `dilateRight`). One question at a time, first all of the first
player's and then all of the second's, gives a projective strategy with the same correlation
(`exists_isProjective_correlation_eq`), hence `ω_co` is the supremum over projective strategies
(`commutingOperatorValue_eq_iSup_isProjective`), in the form a soundness proof consumes
(`exists_isProjective_lt_value`). The tensor-product strategies are projective commuting-operator
strategies (`TensorProductStrategy.isProjective_toCommuting`), so the projective model contains both
the tensor-product and the commuting-operator values.

No von Neumann algebra theory is used, and no comparison of projections: the defect projections of
the Naimark partial isometry are never compared, which is what the finite-dimensional dilation of
`MIPRE/Foundations/Dilation.lean` does by counting dimensions.
-/

namespace MIPRE

open scoped InnerProductSpace Kronecker
open Matrix

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

namespace CommutingOperatorStrategy

/-- A commuting-operator strategy is **projective** when every measurement operator is
idempotent; being positive, the operators are then orthogonal projections. -/
def IsProjective (S : CommutingOperatorStrategy X Y A B) : Prop :=
  (∀ x a, IsIdempotentElem (S.E x a)) ∧ ∀ y b, IsIdempotentElem (S.F y b)

/-- The strategy with the two players exchanged. -/
def swap (S : CommutingOperatorStrategy X Y A B) : CommutingOperatorStrategy Y X B A where
  H := S.H
  ψ := S.ψ
  ψ_norm := S.ψ_norm
  E := S.F
  F := S.E
  E_pos := S.F_pos
  F_pos := S.E_pos
  E_sum := S.F_sum
  F_sum := S.E_sum
  commutes y x b a := (S.commutes x y a b).symm

@[simp]
theorem swap_E (S : CommutingOperatorStrategy X Y A B) : S.swap.E = S.F := rfl

@[simp]
theorem swap_F (S : CommutingOperatorStrategy X Y A B) : S.swap.F = S.E := rfl

/-- Exchanging the players transposes the correlation, since the two players' operators
commute. -/
theorem correlation_swap (S : CommutingOperatorStrategy X Y A B) (y : Y) (x : X) (b : B) (a : A) :
    S.swap.correlation y x b a = S.correlation x y a b := by
  show (⟪S.ψ, (S.F y b * S.E x a) S.ψ⟫_ℂ).re = (⟪S.ψ, (S.E x a * S.F y b) S.ψ⟫_ℂ).re
  rw [(S.commutes x y a b).eq]

/-- A question of the first player has an answer: its measurement sums to one on a nonzero
space. -/
theorem nonempty_left (S : CommutingOperatorStrategy X Y A B) (x : X) : Nonempty A := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : (1 : S.H →L[ℂ] S.H) = 0 := by
    rw [← S.E_sum x, Finset.univ_eq_empty, Finset.sum_empty]
  have hψ : S.ψ = 0 := by
    simpa using congrArg (fun T : S.H →L[ℂ] S.H => T S.ψ) h1
  have hn := S.ψ_norm
  rw [hψ, norm_zero] at hn
  exact zero_ne_one hn

/-- A question of the second player has an answer. -/
theorem nonempty_right (S : CommutingOperatorStrategy X Y A B) (y : Y) : Nonempty B :=
  S.swap.nonempty_left y

/-! ## The square roots of the first player's effects -/

/-- The square root of the first player's effect `E^x_a`. -/
noncomputable def sqrtE (S : CommutingOperatorStrategy X Y A B) (x : X) (a : A) :
    S.H →L[ℂ] S.H :=
  CFC.sqrt (S.E x a)

theorem star_sqrtE (S : CommutingOperatorStrategy X Y A B) (x : X) (a : A) :
    star (S.sqrtE x a) = S.sqrtE x a :=
  (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg _)).star_eq

theorem sqrtE_mul_self (S : CommutingOperatorStrategy X Y A B) (x : X) (a : A) :
    S.sqrtE x a * S.sqrtE x a = S.E x a :=
  CFC.sqrt_mul_sqrt_self _ ((ContinuousLinearMap.nonneg_iff_isPositive (S.E x a)).2 (S.E_pos x a))

theorem sum_sqrtE_mul_self (S : CommutingOperatorStrategy X Y A B) (x : X) :
    ∑ a, S.sqrtE x a * S.sqrtE x a = 1 := by
  simp_rw [sqrtE_mul_self]
  exact S.E_sum x

/-- The square roots commute with the second player's operators. -/
theorem commute_F_sqrtE (S : CommutingOperatorStrategy X Y A B) (x : X) (y : Y) (a : A) (b : B) :
    Commute (S.F y b) (S.sqrtE x a) :=
  (Commute.cfcₙ_nnreal (S.commutes x y a b) _).symm

/-! ## The dilation of one question of the first player -/

section Dilation

variable [DecidableEq X] [DecidableEq A]

/-- The dilated projection-valued measure of the question `x`, as a matrix of operators on
`S.H ⊗ ℂ^(A ⊕ A)`: the Halmos dilation of the Naimark matrix of `a ↦ √E^x_a` at `a₀`. -/
noncomputable def dilProj (S : CommutingOperatorStrategy X Y A B) (x : X) (a₀ a : A) :
    Matrix (A ⊕ A) (A ⊕ A) (S.H →L[ℂ] S.H) :=
  Halmos.proj (Halmos.naimark (S.sqrtE x) a₀) a

omit [DecidableEq X] in
theorem isStarProjection_dilProj (S : CommutingOperatorStrategy X Y A B) (x : X) (a₀ a : A) :
    IsStarProjection (S.dilProj x a₀ a) :=
  Halmos.isStarProjection_proj
    (Halmos.naimark_mul_conjTranspose_mul (S.star_sqrtE x) (S.sum_sqrtE_mul_self x) a₀) a

omit [DecidableEq X] in
theorem sum_dilProj (S : CommutingOperatorStrategy X Y A B) (x : X) (a₀ : A) :
    ∑ a, S.dilProj x a₀ a = 1 :=
  Halmos.sum_proj
    (Halmos.naimark_mul_conjTranspose_mul (S.star_sqrtE x) (S.sum_sqrtE_mul_self x) a₀)

omit [DecidableEq X] in
theorem dilProj_inl_inl (S : CommutingOperatorStrategy X Y A B) (x : X) (a₀ a : A) :
    S.dilProj x a₀ a (Sum.inl a₀) (Sum.inl a₀) = S.E x a := by
  rw [dilProj, Halmos.proj_naimark_inl_inl (S.star_sqrtE x) (S.sum_sqrtE_mul_self x),
    sqrtE_mul_self]

omit [DecidableEq X] in
theorem commute_diagonal_F_dilProj (S : CommutingOperatorStrategy X Y A B) (x : X) (y : Y)
    (a₀ a : A) (b : B) :
    Commute (diagonal fun _ : A ⊕ A => S.F y b) (S.dilProj x a₀ a) :=
  Halmos.commute_diagonal_proj_naimark (S.star_sqrtE x) (fun a' => S.commute_F_sqrtE x y a' b)
    a₀ a

/-- **The commutation-preserving dilation of the first player's question `x`**, on
`S.H ⊗ ℂ^(A ⊕ A)` with the state `ψ ⊗ e_{inl a₀}`: the first player measures the dilated
projection-valued measure at `x` and `E^{x'}_a ⊗ 1` elsewhere, the second measures
`F^y_b ⊗ 1`. -/
noncomputable def dilateLeft (S : CommutingOperatorStrategy X Y A B) (x : X) (a₀ : A) :
    CommutingOperatorStrategy X Y A B where
  H := OperatorMatrix.Ampl (A ⊕ A) S.H
  ψ := OperatorMatrix.emb (Sum.inl a₀) S.ψ
  ψ_norm := by rw [OperatorMatrix.norm_emb, S.ψ_norm]
  E x' a := if x' = x then OperatorMatrix.toCLM (S.dilProj x a₀ a)
    else OperatorMatrix.amplify (ι := A ⊕ A) (H := S.H) (S.E x' a)
  F y b := OperatorMatrix.amplify (ι := A ⊕ A) (H := S.H) (S.F y b)
  E_pos x' a := by
    by_cases h : x' = x
    · rw [if_pos h]
      exact OperatorMatrix.isPositive_toCLM_of_isStarProjection
        (S.isStarProjection_dilProj x a₀ a)
    · rw [if_neg h]
      exact OperatorMatrix.isPositive_toCLM_diagonal (S.E_pos x' a)
  F_pos y b := OperatorMatrix.isPositive_toCLM_diagonal (S.F_pos y b)
  E_sum x' := by
    by_cases h : x' = x
    · simp only [if_pos h]
      rw [← OperatorMatrix.toCLM_sum, S.sum_dilProj x a₀, OperatorMatrix.toCLM_one]
    · simp only [if_neg h]
      rw [← map_sum, S.E_sum x', map_one]
  F_sum y := by rw [← map_sum, S.F_sum y, map_one]
  commutes x' y a b := by
    by_cases h : x' = x
    · rw [if_pos h]
      exact ((S.commute_diagonal_F_dilProj x y a₀ a b).symm).map
        (OperatorMatrix.toCLMStarAlgHom (ι := A ⊕ A) (H := S.H))
    · rw [if_neg h]
      exact (S.commutes x' y a b).map (OperatorMatrix.amplify (ι := A ⊕ A) (H := S.H))

theorem dilateLeft_E_self (S : CommutingOperatorStrategy X Y A B) (x : X) (a₀ a : A) :
    (S.dilateLeft x a₀).E x a = OperatorMatrix.toCLM (S.dilProj x a₀ a) :=
  if_pos rfl

theorem dilateLeft_E_of_ne (S : CommutingOperatorStrategy X Y A B) {x x' : X} (h : x' ≠ x)
    (a₀ a : A) :
    (S.dilateLeft x a₀).E x' a = OperatorMatrix.amplify (ι := A ⊕ A) (H := S.H) (S.E x' a) :=
  if_neg h

theorem dilateLeft_F (S : CommutingOperatorStrategy X Y A B) (x : X) (a₀ : A) (y : Y) (b : B) :
    (S.dilateLeft x a₀).F y b = OperatorMatrix.amplify (ι := A ⊕ A) (H := S.H) (S.F y b) :=
  rfl

/-- **The dilation preserves the correlation.** -/
theorem correlation_dilateLeft (S : CommutingOperatorStrategy X Y A B) (x : X) (a₀ : A) :
    (S.dilateLeft x a₀).correlation = S.correlation := by
  funext x' y a b
  show (⟪OperatorMatrix.emb (ι := A ⊕ A) (Sum.inl a₀) S.ψ,
    (if x' = x then OperatorMatrix.toCLM (S.dilProj x a₀ a)
      else OperatorMatrix.amplify (ι := A ⊕ A) (H := S.H) (S.E x' a))
      (OperatorMatrix.amplify (ι := A ⊕ A) (H := S.H) (S.F y b)
        (OperatorMatrix.emb (Sum.inl a₀) S.ψ))⟫_ℂ).re =
      (⟪S.ψ, S.E x' a (S.F y b S.ψ)⟫_ℂ).re
  simp only [OperatorMatrix.amplify_apply]
  rw [OperatorMatrix.toCLM_diagonal_emb (S.F y b)]
  by_cases h : x' = x
  · subst h
    rw [if_pos rfl, OperatorMatrix.inner_emb_toCLM_emb, dilProj_inl_inl]
  · rw [if_neg h, OperatorMatrix.toCLM_diagonal_emb, OperatorMatrix.inner_emb_emb]

theorem isIdempotentElem_dilateLeft_E_self (S : CommutingOperatorStrategy X Y A B) (x : X)
    (a₀ a : A) : IsIdempotentElem ((S.dilateLeft x a₀).E x a) := by
  rw [dilateLeft_E_self]
  exact (OperatorMatrix.isStarProjection_toCLM
    (S.isStarProjection_dilProj x a₀ a)).isIdempotentElem

theorem isIdempotentElem_dilateLeft_E_of_ne (S : CommutingOperatorStrategy X Y A B) {x x' : X}
    (h : x' ≠ x) (a₀ : A) {a : A} (hE : IsIdempotentElem (S.E x' a)) :
    IsIdempotentElem ((S.dilateLeft x a₀).E x' a) := by
  rw [dilateLeft_E_of_ne _ h]
  exact hE.map _

theorem isIdempotentElem_dilateLeft_F (S : CommutingOperatorStrategy X Y A B) (x : X) (a₀ : A)
    {y : Y} {b : B} (hF : IsIdempotentElem (S.F y b)) :
    IsIdempotentElem ((S.dilateLeft x a₀).F y b) := by
  rw [dilateLeft_F]
  exact hF.map _

end Dilation

/-! ## The dilation of one question of the second player -/

section DilationRight

variable [DecidableEq Y] [DecidableEq B]

/-- The commutation-preserving dilation of the second player's question `y`: the first
player's dilation, with the players exchanged. -/
noncomputable def dilateRight (S : CommutingOperatorStrategy X Y A B) (y : Y) (b₀ : B) :
    CommutingOperatorStrategy X Y A B :=
  (S.swap.dilateLeft y b₀).swap

theorem correlation_dilateRight (S : CommutingOperatorStrategy X Y A B) (y : Y) (b₀ : B) :
    (S.dilateRight y b₀).correlation = S.correlation := by
  funext x y' a b
  rw [dilateRight, correlation_swap, correlation_dilateLeft, correlation_swap]

theorem isIdempotentElem_dilateRight_F_self (S : CommutingOperatorStrategy X Y A B) (y : Y)
    (b₀ b : B) : IsIdempotentElem ((S.dilateRight y b₀).F y b) :=
  S.swap.isIdempotentElem_dilateLeft_E_self y b₀ b

theorem isIdempotentElem_dilateRight_F_of_ne (S : CommutingOperatorStrategy X Y A B) {y y' : Y}
    (h : y' ≠ y) (b₀ : B) {b : B} (hF : IsIdempotentElem (S.F y' b)) :
    IsIdempotentElem ((S.dilateRight y b₀).F y' b) :=
  S.swap.isIdempotentElem_dilateLeft_E_of_ne h b₀ hF

theorem isIdempotentElem_dilateRight_E (S : CommutingOperatorStrategy X Y A B) (y : Y) (b₀ : B)
    {x : X} {a : A} (hE : IsIdempotentElem (S.E x a)) :
    IsIdempotentElem ((S.dilateRight y b₀).E x a) :=
  S.swap.isIdempotentElem_dilateLeft_F y b₀ hE

end DilationRight

/-! ## Every strategy has a projective one with the same correlation -/

/-- **Every commuting-operator strategy has a projective one with the same correlation**:
the first player's questions are dilated one at a time, then the second player's. -/
theorem exists_isProjective_correlation_eq (S : CommutingOperatorStrategy X Y A B) :
    ∃ T : CommutingOperatorStrategy X Y A B,
      T.IsProjective ∧ T.correlation = S.correlation := by
  classical
  have hA : ∀ s : Finset X, ∃ T : CommutingOperatorStrategy X Y A B,
      T.correlation = S.correlation ∧ ∀ x ∈ s, ∀ a, IsIdempotentElem (T.E x a) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨S, rfl, by simp⟩
    | insert x s _ ih =>
      obtain ⟨T, hT, hTs⟩ := ih
      have := T.nonempty_left x
      refine ⟨T.dilateLeft x (Classical.arbitrary A), (T.correlation_dilateLeft _ _).trans hT,
        fun x' hx' a => ?_⟩
      by_cases h : x' = x
      · subst h
        exact T.isIdempotentElem_dilateLeft_E_self _ _ _
      · exact T.isIdempotentElem_dilateLeft_E_of_ne h _
          (hTs x' ((Finset.mem_insert.1 hx').resolve_left h) a)
  obtain ⟨T, hT, hTE⟩ := hA Finset.univ
  have hB : ∀ t : Finset Y, ∃ T' : CommutingOperatorStrategy X Y A B,
      T'.correlation = S.correlation ∧ (∀ x a, IsIdempotentElem (T'.E x a)) ∧
        ∀ y ∈ t, ∀ b, IsIdempotentElem (T'.F y b) := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨T, hT, fun x a => hTE x (Finset.mem_univ x) a, by simp⟩
    | insert y t _ ih =>
      obtain ⟨T', hT', hT'E, hT'F⟩ := ih
      have := T'.nonempty_right y
      refine ⟨T'.dilateRight y (Classical.arbitrary B),
        (T'.correlation_dilateRight _ _).trans hT',
        fun x a => T'.isIdempotentElem_dilateRight_E _ _ (hT'E x a), fun y' hy' b => ?_⟩
      by_cases h : y' = y
      · subst h
        exact T'.isIdempotentElem_dilateRight_F_self _ _ _
      · exact T'.isIdempotentElem_dilateRight_F_of_ne h _
          (hT'F y' ((Finset.mem_insert.1 hy').resolve_left h) b)
  obtain ⟨T', hT', hT'E, hT'F⟩ := hB Finset.univ
  exact ⟨T', ⟨hT'E, fun y b => hT'F y (Finset.mem_univ y) b⟩, hT'⟩

/-- Every commuting-operator strategy has a projective one with the same value. -/
theorem exists_isProjective_value_eq (S : CommutingOperatorStrategy X Y A B) (G : Game X Y A B) :
    ∃ T : CommutingOperatorStrategy X Y A B, T.IsProjective ∧ T.value G = S.value G := by
  obtain ⟨T, hT, hc⟩ := S.exists_isProjective_correlation_eq
  exact ⟨T, hT, by rw [value_eq_payoff, value_eq_payoff, hc]⟩

end CommutingOperatorStrategy

/-- **The commuting-operator value is attained on projective strategies**: it is the supremum of
the values of the projective commuting-operator strategies. -/
theorem commutingOperatorValue_eq_iSup_isProjective (G : Game X Y A B) :
    commutingOperatorValue G =
      ⨆ T : {T : CommutingOperatorStrategy X Y A B // T.IsProjective}, T.1.value G := by
  have hbdd : BddAbove (Set.range fun T : {T : CommutingOperatorStrategy X Y A B //
      T.IsProjective} => T.1.value G) :=
    ⟨1, by rintro _ ⟨T, rfl⟩; exact T.1.value_le_one G⟩
  refine le_antisymm (Real.iSup_le (fun S => ?_) (Real.iSup_nonneg fun T => T.1.value_nonneg G))
    (Real.iSup_le (fun T => T.1.value_le_commutingOperatorValue G)
      (commutingOperatorValue_nonneg G))
  obtain ⟨T, hT, hv⟩ := S.exists_isProjective_value_eq G
  rw [← hv]
  exact le_ciSup hbdd ⟨T, hT⟩

/-- **A strategy witnessing a lower bound on `ω_co` can be taken projective**: the form in which a
soundness proof consumes the dilation. -/
theorem exists_isProjective_lt_value {G : Game X Y A B} {t : ℝ} (ht : 0 ≤ t)
    (h : t < commutingOperatorValue G) :
    ∃ T : CommutingOperatorStrategy X Y A B, T.IsProjective ∧ t < T.value G := by
  rcases isEmpty_or_nonempty (CommutingOperatorStrategy X Y A B) with hE | hne
  · rw [commutingOperatorValue, Real.iSup_of_isEmpty] at h
    exact absurd h (not_lt.2 ht)
  · obtain ⟨S, hS⟩ := exists_lt_of_lt_ciSup h
    obtain ⟨T, hT, hv⟩ := S.exists_isProjective_value_eq G
    exact ⟨T, hT, hv ▸ hS⟩

/-- **Tensor-product strategies are projective commuting-operator strategies**, so the
projective model contains the tensor-product model. -/
theorem TensorProductStrategy.isProjective_toCommuting {G : Game X Y A B}
    (S : TensorProductStrategy G) : S.toCommuting.IsProjective := by
  refine ⟨fun x a => ?_, fun y b => ?_⟩
  · show IsIdempotentElem (Matrix.toEuclideanCLM (𝕜 := ℂ)
      (S.PA.M x a ⊗ₖ (1 : Matrix (Fin S.dB) (Fin S.dB) ℂ)))
    rw [IsIdempotentElem, ← map_mul, ← Matrix.mul_kronecker_mul, S.PA.projective,
      Matrix.mul_one]
  · show IsIdempotentElem (Matrix.toEuclideanCLM (𝕜 := ℂ)
      ((1 : Matrix (Fin S.dA) (Fin S.dA) ℂ) ⊗ₖ S.PB.M y b))
    rw [IsIdempotentElem, ← map_mul, ← Matrix.mul_kronecker_mul, S.PB.projective,
      Matrix.mul_one]

end MIPRE

end

/- MIPRE.Foundations.OracularComplete -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# Completeness of oracularization

Item 1 of blueprint `thm:oracularization`: a value-`1` PCC strategy for the input game gives
one for the oracularized game of `MIPRE.SeededGame.oracular`.

The honest oracle measures the input strategy's *two* measurements jointly: at seed `z` its
operator for the answer pair `(a, b)` is `M^{(false, L^𝖠 z)}_a · M^{(true, L^𝖡 z)}_b`. That
product is a projection exactly because the two commute, which is what `IsPCC` supplies at the
question pair the seed determines — and the seed always determines a pair of positive weight,
since `z` itself lies in its fibre (`dist_pos`).

Repair 2 of `rem:oracularization-repairs` --- that the completeness witness has *identical
measurement operators* for the two players rather than a symmetric state, the campaign having
found the symmetry claim unjustified --- is structural here: a `SyncStrategy` is one family of
projective measurements played by both players, so there is nothing to arrange.
-/

namespace MIPRE

open Finset Matrix

namespace SeededGame

variable {V A : Type*} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype A] [DecidableEq A]
variable (S : SeededGame V A)

/-! ## The seed always lands on a question pair of positive weight -/

omit [Fintype A] [DecidableEq A] in

theorem dist_pos (z : V) : 0 < S.dist (S.LA z) (S.LB z) := by
  have hcard : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine div_pos ?_ hcard
  have hz : z ∈ univ.filter fun w => S.LA w = S.LA z ∧ S.LB w = S.LB z :=
    mem_filter.mpr ⟨mem_univ z, rfl, rfl⟩
  exact_mod_cast Finset.card_pos.mpr ⟨z, hz⟩

theorem doubled_mu_pos (z : V) :
    0 < S.toGame.doubled.μ (false, S.LA z) (true, S.LB z) := by
  rw [Game.doubled_μ]
  simpa using S.dist_pos z

/-! ## The oracle's joint measurement -/

variable {S}

/-- The commutation the oracle's joint measurement needs, from `IsPCC` at the question pair the
seed determines. -/
theorem commute_of_isPCC {T : SyncStrategy S.toGame.doubled} (hT : T.IsPCC)
    (z : V) (a b : A) :
    T.P.M (false, S.LA z) a * T.P.M (true, S.LB z) b
      = T.P.M (true, S.LB z) b * T.P.M (false, S.LA z) a :=
  hT _ _ (S.doubled_mu_pos z) a b

variable (S)

/-- The operators of the honest oracularized strategy: an oracle measures the input strategy's
two measurements jointly, an isolated player the one the input strategy would have used, and a
shape that does not match the role gets `0`. -/
noncomputable def oracleOp (T : SyncStrategy S.toGame.doubled) :
    Role × V → OAns A → Matrix (Fin T.d) (Fin T.d) ℂ
  | (.oracle, z), .pair a b => T.P.M (false, S.LA z) a * T.P.M (true, S.LB z) b
  | (.alice, x), .single a => T.P.M (false, x) a
  | (.bob, y), .single b => T.P.M (true, y) b
  | _, _ => 0

variable {S}

@[simp] theorem oracleOp_oracle_pair (T : SyncStrategy S.toGame.doubled) (z : V) (a b : A) :
    S.oracleOp T (.oracle, z) (.pair a b)
      = T.P.M (false, S.LA z) a * T.P.M (true, S.LB z) b := rfl

@[simp] theorem oracleOp_oracle_single (T : SyncStrategy S.toGame.doubled) (z : V) (a : A) :
    S.oracleOp T (.oracle, z) (.single a) = 0 := rfl

@[simp] theorem oracleOp_alice_single (T : SyncStrategy S.toGame.doubled) (x : V) (a : A) :
    S.oracleOp T (.alice, x) (.single a) = T.P.M (false, x) a := rfl

@[simp] theorem oracleOp_alice_pair (T : SyncStrategy S.toGame.doubled) (x : V) (a b : A) :
    S.oracleOp T (.alice, x) (.pair a b) = 0 := rfl

@[simp] theorem oracleOp_bob_single (T : SyncStrategy S.toGame.doubled) (y : V) (b : A) :
    S.oracleOp T (.bob, y) (.single b) = T.P.M (true, y) b := rfl

@[simp] theorem oracleOp_bob_pair (T : SyncStrategy S.toGame.doubled) (y : V) (a b : A) :
    S.oracleOp T (.bob, y) (.pair a b) = 0 := rfl

/-- The honest oracularized measurement family. Projectivity of the oracle's operators is
where the commutation of `IsPCC` is used. -/
noncomputable def oracleMeas (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC) :
    ProjectiveMeasurement (Role × V) (OAns A) (Matrix (Fin T.d) (Fin T.d) ℂ) where
  M := S.oracleOp T
  selfAdjoint := by
    rintro ⟨r, z⟩ u
    cases r <;> cases u
    · simp only [oracleOp_oracle_pair, star_mul, T.P.selfAdjoint]
      exact (commute_of_isPCC hT z _ _).symm
    · simp
    · simp
    · simp [T.P.selfAdjoint]
    · simp
    · simp [T.P.selfAdjoint]
  projective := by
    rintro ⟨r, z⟩ u
    cases r <;> cases u
    · rename_i a b
      have hP := T.P.projective (false, S.LA z) a
      have hQ := T.P.projective (true, S.LB z) b
      calc T.P.M (false, S.LA z) a * T.P.M (true, S.LB z) b *
              (T.P.M (false, S.LA z) a * T.P.M (true, S.LB z) b)
          = T.P.M (false, S.LA z) a * (T.P.M (true, S.LB z) b *
              T.P.M (false, S.LA z) a) * T.P.M (true, S.LB z) b := by noncomm_ring
        _ = T.P.M (false, S.LA z) a * (T.P.M (false, S.LA z) a *
              T.P.M (true, S.LB z) b) * T.P.M (true, S.LB z) b := by
            rw [← commute_of_isPCC hT z a b]
        _ = T.P.M (false, S.LA z) a * T.P.M (false, S.LA z) a *
              (T.P.M (true, S.LB z) b * T.P.M (true, S.LB z) b) := by noncomm_ring
        _ = T.P.M (false, S.LA z) a * T.P.M (true, S.LB z) b := by rw [hP, hQ]
    · simp
    · simp
    · simp [T.P.projective]
    · simp
    · simp [T.P.projective]
  normalized := by
    rintro ⟨r, z⟩
    cases r
    · rw [OAns.sum_eq]
      simp only [oracleOp_oracle_pair, oracleOp_oracle_single, Finset.sum_const_zero, add_zero]
      rw [Fintype.sum_prod_type, ← Fintype.sum_mul_sum, T.P.normalized, T.P.normalized, one_mul]
    · rw [OAns.sum_eq]
      simp only [oracleOp_alice_pair, oracleOp_alice_single, Finset.sum_const_zero, zero_add]
      exact T.P.normalized _
    · rw [OAns.sum_eq]
      simp only [oracleOp_bob_pair, oracleOp_bob_single, Finset.sum_const_zero, zero_add]
      exact T.P.normalized _

@[simp] theorem oracleMeas_M (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC) :
    (S.oracleMeas T hT).M = S.oracleOp T := rfl

/-! ## The support of the oracularized question distribution

Two questions of positive weight come from one seed. Everything the case analysis below needs
about `oDist` is in these two lemmas: equal roles force equal questions, so orthogonality is
available at a repeated question, and an oracle paired with an isolated player is paired with
*that player's own* question. -/

omit [Nonempty V] [Fintype A] [DecidableEq A] in
/-- On the support of `oDist` the two questions are read off one seed. -/
theorem exists_of_oDist_pos {p q : Role × V} (h : 0 < S.oDist p q) :
    ∃ r₁ r₂ z, S.oquestion r₁ z = p ∧ S.oquestion r₂ z = q := by
  by_contra hc
  push Not at hc
  rw [oDist] at h
  refine absurd (Finset.sum_eq_zero fun s _ => ?_) h.ne'
  obtain ⟨r₁, r₂, z⟩ := s
  have hne : (S.oquestion r₁ z, S.oquestion r₂ z) ≠ (p, q) := by
    intro he
    rw [Prod.ext_iff] at he
    exact hc r₁ r₂ z he.1 he.2
  simp [hne]

omit [Nonempty V] [Fintype A] [DecidableEq A] in
/-- On the support, equal roles mean equal questions. -/
theorem eq_of_oDist_pos_of_fst_eq {p q : Role × V} (h : 0 < S.oDist p q) (hr : p.1 = q.1) :
    p = q := by
  obtain ⟨r₁, r₂, z, hp, hq⟩ := exists_of_oDist_pos h
  have h1 : r₁ = p.1 := by rw [← hp, oquestion_fst]
  have h2 : r₂ = q.1 := by rw [← hq, oquestion_fst]
  have hrr : r₁ = r₂ := by rw [h1, h2]; exact hr
  rw [← hp, ← hq, hrr]

/-! ## Rejected answers are zero operators

The honest oracle's operator at a pair the original predicate rejects is not merely
improbable: it is `0`. This is where faithfulness of the normalized trace
(`SyncStrategy.eq_zero_of_trace_re_eq_zero`) earns its keep, and it is what makes the case
analysis of the decider's seven checks short. -/

/-- An answer whose shape does not match the role gets the zero operator. -/
theorem oracleOp_eq_zero_of_shapeOk (T : SyncStrategy S.toGame.doubled) {p : Role × V}
    {u : OAns A} (h : shapeOk p.1 u = false) : S.oracleOp T p u = 0 := by
  obtain ⟨r, z⟩ := p
  cases r <;> cases u <;> simp_all [shapeOk]

/-- An oracle's answer pair that the original predicate rejects gets the zero operator. -/
theorem oracleOp_eq_zero_of_gameCheck (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC)
    (hval : T.value = 1) {p : Role × V} {u : OAns A} (h : S.gameCheck p u = false) :
    S.oracleOp T p u = 0 := by
  obtain ⟨r, z⟩ := p
  cases r <;> cases u <;> simp only [gameCheck, Bool.true_eq_false] at h
  rename_i a b
  have hD : S.toGame.doubled.D (false, S.LA z) (true, S.LB z) a b = false := by
    simpa using h
  exact T.eq_zero_of_trace_re_eq_zero
    ((S.oracleMeas T hT).selfAdjoint (.oracle, z) (.pair a b))
    ((S.oracleMeas T hT).projective (.oracle, z) (.pair a b))
    (T.re_eq_zero_of_value_eq_one hval (S.doubled_mu_pos z) hD)

/-! ## The two consistency checks

An oracle's component for a player's role and that player's own answer are measured by
operators at the *same* question of the doubled game, so orthogonality applies once the
oracle's other factor has been commuted out of the way. -/

/-- Transposing a vanishing product: the operators are self-adjoint, so one order vanishes
exactly when the other does. -/
theorem oracleOp_mul_eq_zero_of_swap (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC)
    {p q : Role × V} {u v : OAns A} (h : S.oracleOp T q v * S.oracleOp T p u = 0) :
    S.oracleOp T p u * S.oracleOp T q v = 0 := by
  have h1 : star (S.oracleOp T p u) = S.oracleOp T p u := by
    simpa using (S.oracleMeas T hT).selfAdjoint p u
  have h2 : star (S.oracleOp T q v) = S.oracleOp T q v := by
    simpa using (S.oracleMeas T hT).selfAdjoint q v
  have := congrArg star h
  rwa [star_mul, h1, h2, star_zero] at this

/-- Check 2(b) for Alice: the oracle's first component against Alice's answer. -/
theorem oracleOp_oracle_mul_alice (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC) (z : V)
    {a a' : A} (b : A) (h : a ≠ a') :
    S.oracleOp T (.oracle, z) (.pair a b) * S.oracleOp T (.alice, S.LA z) (.single a') = 0 := by
  simp only [oracleOp_oracle_pair, oracleOp_alice_single]
  calc T.P.M (false, S.LA z) a * T.P.M (true, S.LB z) b * T.P.M (false, S.LA z) a'
      = T.P.M (false, S.LA z) a * (T.P.M (true, S.LB z) b * T.P.M (false, S.LA z) a') := by
        noncomm_ring
    _ = T.P.M (false, S.LA z) a * (T.P.M (false, S.LA z) a' * T.P.M (true, S.LB z) b) := by
        rw [← commute_of_isPCC hT z a' b]
    _ = T.P.M (false, S.LA z) a * T.P.M (false, S.LA z) a' * T.P.M (true, S.LB z) b := by
        noncomm_ring
    _ = 0 := by rw [T.orthogonal (false, S.LA z) h, Matrix.zero_mul]

/-- Check 2(b) for Bob: the oracle's second component against Bob's answer. -/
theorem oracleOp_oracle_mul_bob (T : SyncStrategy S.toGame.doubled) (z : V) (a : A)
    {b b' : A} (h : b ≠ b') :
    S.oracleOp T (.oracle, z) (.pair a b) * S.oracleOp T (.bob, S.LB z) (.single b') = 0 := by
  simp only [oracleOp_oracle_pair, oracleOp_bob_single]
  rw [Matrix.mul_assoc, T.orthogonal (true, S.LB z) h, Matrix.mul_zero]

/-! ## The honest oracularized strategy, and its value

`fig:oracle-decider` runs seven checks, and each one that can fail makes one of the two
operators, or their product, zero: a shape mismatch and a rejected oracle pair by
`oracleOp_eq_zero_of_shapeOk` and `oracleOp_eq_zero_of_gameCheck`, check 2(a) by orthogonality
at a repeated question (which the support lemma makes available), and check 2(b) by the two
lemmas above. So the strategy never produces a rejected outcome, and
`MIPRE.tracialValue_eq_one_of_re_eq_zero` turns that into value `1`. -/

variable (S)

/-- The honest strategy for the oracularized game: the same Hilbert space as the input
strategy, the joint measurement for an oracle, and the input strategy's own measurement for an
isolated player. -/
noncomputable def oracleStrategy (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC) :
    SyncStrategy S.oracular where
  d := T.d
  d_pos := T.d_pos
  P := S.oracleMeas T hT

variable {S}

@[simp] theorem oracleStrategy_d (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC) :
    (S.oracleStrategy T hT).d = T.d := rfl

/-- **No rejected outcome.** At any question pair of positive weight, the honest operators for
a rejected answer pair multiply to zero. -/
theorem oracleOp_mul_eq_zero (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC)
    (hval : T.value = 1) {p q : Role × V} (hμ : 0 < S.oDist p q) {u v : OAns A}
    (hrej : S.oaccepts p q u v = false) :
    S.oracleOp T p u * S.oracleOp T q v = 0 := by
  simp only [oaccepts, Bool.and_eq_false_iff] at hrej
  rcases hrej with ((((((h | h) | h) | h) | h) | h) | h)
  · rw [oracleOp_eq_zero_of_shapeOk T h, Matrix.zero_mul]
  · rw [oracleOp_eq_zero_of_shapeOk T h, Matrix.mul_zero]
  · rw [oracleOp_eq_zero_of_gameCheck T hT hval h, Matrix.zero_mul]
  · rw [oracleOp_eq_zero_of_gameCheck T hT hval h, Matrix.mul_zero]
  · -- check 2(a): equal roles, unequal answers. On the support equal roles mean equal
    -- questions, so this is orthogonality of distinct outcomes.
    by_cases hpq : p.1 = q.1
    · have huv : u ≠ v := by simpa [hpq] using h
      have hp : p = q := eq_of_oDist_pos_of_fst_eq hμ hpq
      subst hp
      exact (S.oracleStrategy T hT).orthogonal p huv
    · simp [hpq] at h
  · -- check 2(b), the oracle first
    obtain ⟨r₁, r₂, z, hp, hq⟩ := exists_of_oDist_pos hμ
    subst hp; subst hq
    cases r₁ <;> cases r₂ <;> cases u <;> cases v <;>
      simp only [oquestion, oracleVsPlayer, Bool.true_eq_false, decide_eq_false_iff_not] at h ⊢
    · exact oracleOp_oracle_mul_alice T hT z _ h
    · exact oracleOp_oracle_mul_bob T z _ h
  · -- check 2(b), the isolated player first
    refine oracleOp_mul_eq_zero_of_swap T hT ?_
    obtain ⟨r₁, r₂, z, hp, hq⟩ := exists_of_oDist_pos hμ
    subst hp; subst hq
    cases r₁ <;> cases r₂ <;> cases u <;> cases v <;>
      simp only [oquestion, oracleVsPlayer, Bool.true_eq_false, decide_eq_false_iff_not] at h ⊢
    · exact oracleOp_oracle_mul_alice T hT z _ h
    · exact oracleOp_oracle_mul_bob T z _ h

/-- **Completeness of oracularization** (item 1 of blueprint `thm:oracularization`): a
value-`1` PCC synchronous strategy for the input game gives a value-`1` synchronous strategy
for the oracularized game, on the same Hilbert space and with the same operators. -/
theorem oracleStrategy_value_eq_one (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC)
    (hval : T.value = 1) : (S.oracleStrategy T hT).value = 1 := by
  rw [SyncStrategy.value_eq_tracialValue]
  refine tracialValue_eq_one_of_re_eq_zero S.oracular _ _ ?_
  intro p q hμ u v hrej
  rw [show (S.oracleStrategy T hT).P.M p u * (S.oracleStrategy T hT).P.M q v = 0 from
    oracleOp_mul_eq_zero T hT hval hμ hrej]
  rw [normalizedTrace_apply, Matrix.trace_zero, mul_zero, Complex.zero_re]

/-! ## The honest strategy is PCC

Every honest operator at seed `z` is a product of factors drawn from the four atoms
`M^{(\mathsf{false}, L^𝖠 z)}_a` and `M^{(\mathsf{true}, L^𝖡 z)}_b`, and those atoms commute
pairwise: two at one question because distinct outcomes are orthogonal
(`SyncStrategy.orthogonal`) and equal ones are equal, and one of each because the input
strategy is PCC. So the case analysis is `Commute.mul_left` and `Commute.mul_right` over the
nine role pairs. -/

theorem oracleOp_commute (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC)
    {p q : Role × V} (hμ : 0 < S.oDist p q) (u v : OAns A) :
    S.oracleOp T p u * S.oracleOp T q v = S.oracleOp T q v * S.oracleOp T p u := by
  obtain ⟨r₁, r₂, z, hp, hq⟩ := exists_of_oDist_pos hμ
  subst hp; subst hq
  -- the four atoms at seed `z` commute pairwise
  have c1 : ∀ a a' : A, Commute (T.P.M (false, S.LA z) a) (T.P.M (false, S.LA z) a') := by
    intro a a'
    by_cases h : a = a'
    · rw [h]
    · show _ * _ = _ * _
      rw [T.orthogonal (false, S.LA z) h, T.orthogonal (false, S.LA z) (Ne.symm h)]
  have c2 : ∀ b b' : A, Commute (T.P.M (true, S.LB z) b) (T.P.M (true, S.LB z) b') := by
    intro b b'
    by_cases h : b = b'
    · rw [h]
    · show _ * _ = _ * _
      rw [T.orthogonal (true, S.LB z) h, T.orthogonal (true, S.LB z) (Ne.symm h)]
  have c3 : ∀ a b : A, Commute (T.P.M (false, S.LA z) a) (T.P.M (true, S.LB z) b) :=
    fun a b => commute_of_isPCC hT z a b
  -- hence every honest operator at seed `z` commutes with each atom
  have kA : ∀ (r : Role) (w : OAns A) (a : A),
      Commute (S.oracleOp T (S.oquestion r z) w) (T.P.M (false, S.LA z) a) := by
    intro r w a
    cases r <;> cases w <;>
      simp only [oquestion, oracleOp_oracle_pair, oracleOp_oracle_single, oracleOp_alice_pair,
        oracleOp_alice_single, oracleOp_bob_pair, oracleOp_bob_single] <;>
      first
        | exact Commute.zero_left _
        | exact c1 _ _
        | exact (c3 _ _).symm
        | exact Commute.mul_left (c1 _ _) ((c3 _ _).symm)
  have kB : ∀ (r : Role) (w : OAns A) (b : A),
      Commute (S.oracleOp T (S.oquestion r z) w) (T.P.M (true, S.LB z) b) := by
    intro r w b
    cases r <;> cases w <;>
      simp only [oquestion, oracleOp_oracle_pair, oracleOp_oracle_single, oracleOp_alice_pair,
        oracleOp_alice_single, oracleOp_bob_pair, oracleOp_bob_single] <;>
      first
        | exact Commute.zero_left _
        | exact c2 _ _
        | exact c3 _ _
        | exact Commute.mul_left (c3 _ _) (c2 _ _)
  -- so it commutes with every honest operator, by induction on the second one's shape
  cases r₂ <;> cases v <;>
    simp only [oquestion, oracleOp_oracle_pair, oracleOp_oracle_single, oracleOp_alice_pair,
      oracleOp_alice_single, oracleOp_bob_pair, oracleOp_bob_single] <;>
    first
      | exact Commute.zero_right _
      | exact kA _ _ _
      | exact kB _ _ _
      | exact Commute.mul_right (kA _ _ _) (kB _ _ _)

/-- **The honest oracularized strategy is PCC.** -/
theorem isPCC_oracleStrategy (T : SyncStrategy S.toGame.doubled) (hT : T.IsPCC) :
    (S.oracleStrategy T hT).IsPCC :=
  fun _ _ hμ u v => oracleOp_commute T hT hμ u v

end SeededGame

end MIPRE

end


