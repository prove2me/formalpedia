-- Prove2me | Definitions.hex_28.hex_51.Def_WeilConjectures_TraceFormula_CorollaryPNHcHyper
-- name    : WeilConjectures_TraceFormula_CorollaryPNHcHyper
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:11:35.277959+00:00
-- url     : https://prove2.me/theorems/2851accf-326b-5eaf-a8f0-8ac2284bd53a
-- title:
--   A hyperplane of projective space as a closed subscheme
-- statement:
--   For a commutative ring $R$ and $n\in\mathbb N$:
--   - `hypVar` sends the variables $x_0,\dots,x_n$ of $R[x_0,\dots,x_{n+1}]$ to themselves and $x_{n+1}$ to $0$; `hypHom` is the induced graded ring map $R[x_0,\dots,x_{n+1}]\to R[x_0,\dots,x_n]$, and `hypSec` the inclusion in the other direction, a section of it (`hypHom_hypSec`).
--   - `hyp` $:\mathbb P^n_R\to\mathbb P^{n+1}_R$ is the induced map on $\operatorname{Proj}$, the hyperplane $\{x_{n+1}=0\}$; it is a closed immersion (`isClosedImmersion_hyp`, via surjectivity on the standard affine charts, `surjective_awayMap`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9d.hex_3c.Def_WeilConjectures_TraceFormula_ProjToPNBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A hyperplane of projective space as a closed subscheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MvPolynomial HomogeneousLocalization

namespace WeilConjectures.TraceFormula.ModEll.PNHc

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra

variable (R : Type) [CommRing R] (n : ℕ)

local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1 + 1)) R
local notation "ℬ" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R

/-- The substitution `x_i ↦ x_i` for `i ≤ n`, `x_{n+1} ↦ 0`. -/
def hypVar : Fin (n + 1 + 1) → MvPolynomial (Fin (n + 1)) R := Fin.lastCases 0 X

lemma isHomogeneous_hypVar (i : Fin (n + 1 + 1)) : (hypVar R n i).IsHomogeneous 1 := by
  induction i using Fin.lastCases with
  | last => simp [hypVar, isHomogeneous_zero]
  | cast j => simpa [hypVar] using isHomogeneous_X R j

/-- The graded ring map `R[x₀, …, x_{n+1}] → R[x₀, …, x_n]` setting `x_{n+1} = 0`. -/
def hypHom : 𝒜 →+*ᵍ ℬ where
  toRingHom := (aeval (hypVar R n)).toRingHom
  map_mem {i x} hx := by
    rw [mem_homogeneousSubmodule] at hx ⊢
    simpa using hx.aeval (hypVar R n) (isHomogeneous_hypVar R n)

/-- The graded inclusion `R[x₀, …, x_n] → R[x₀, …, x_{n+1}]`. -/
def hypSec : ℬ →+*ᵍ 𝒜 where
  toRingHom := (rename (Fin.castSucc : Fin (n + 1) → Fin (n + 1 + 1))).toRingHom
  map_mem {i x} hx := by
    rw [mem_homogeneousSubmodule] at hx ⊢
    exact hx.rename_isHomogeneous

lemma hypHom_hypSec (y : MvPolynomial (Fin (n + 1)) R) : hypHom R n (hypSec R n y) = y := by
  change aeval (hypVar R n) (rename Fin.castSucc y) = y
  rw [aeval_rename]
  conv_rhs => rw [← aeval_X_left_apply y]
  congr 1
  ext j
  simp [hypVar]

lemma hypHom_X_castSucc (j : Fin (n + 1)) : hypHom R n (X j.castSucc) = X j := by
  change aeval (hypVar R n) (X j.castSucc) = X j
  simp [hypVar]

lemma hypHom_X_last : hypHom R n (X (Fin.last (n + 1))) = 0 := by
  change aeval (hypVar R n) (X (Fin.last (n + 1))) = 0
  simp [hypVar]

lemma sub_mem_span_X_last (a : MvPolynomial (Fin (n + 1 + 1)) R) :
    a - hypSec R n (hypHom R n a) ∈ Ideal.span {X (Fin.last (n + 1))} := by
  let ψ : MvPolynomial (Fin (n + 1 + 1)) R →ₐ[R] MvPolynomial (Fin (n + 1 + 1)) R :=
    (rename Fin.castSucc).comp (aeval (hypVar R n))
  change a - ψ a ∈ _
  induction a using MvPolynomial.induction_on with
  | C r => simp [ψ]
  | add p q hp hq =>
    rw [map_add, add_sub_add_comm]; exact Ideal.add_mem _ hp hq
  | mul_X p i hp =>
    have hi : X i - ψ (X i) ∈ Ideal.span {(X (Fin.last (n + 1)) : MvPolynomial _ R)} := by
      induction i using Fin.lastCases with
      | last => simp [ψ, hypVar, Ideal.mem_span_singleton_self]
      | cast j => simp [ψ, hypVar]
    have : p * X i - ψ (p * X i) = (p - ψ p) * X i + ψ p * (X i - ψ (X i)) := by
      rw [map_mul]; ring
    rw [this]
    exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ hp) (Ideal.mul_mem_left _ _ hi)

lemma irrelevant_le_map : HomogeneousIdeal.irrelevant ℬ ≤
    (HomogeneousIdeal.irrelevant 𝒜).map (hypHom R n) := by
  rw [← _root_.toIdeal_le_toIdeal_iff]
  refine (ProjSpace.irrelevant_le_span_X R n).trans (Ideal.span_le.mpr ?_)
  rintro _ ⟨j, rfl⟩
  rw [← hypHom_X_castSucc R n j]
  apply Ideal.mem_map_of_mem
  rw [HomogeneousIdeal.mem_iff, HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
    DirectSum.decompose_of_mem_ne 𝒜 (ProjSpace.X_mem_one R (n + 1) _) one_ne_zero]

/-- The hyperplane `ℙ^n_R ⟶ ℙ^{n+1}_R`, `x_{n+1} = 0`. -/
def hyp : PS R n ⟶ PS R (n + 1) := Proj.map (hypHom R n) (irrelevant_le_map R n)

lemma surjective_awayMap (i : Fin (n + 1 + 1)) :
    Function.Surjective (Away.map (hypHom R n) (X i : MvPolynomial (Fin (n + 1 + 1)) R)) := by
  intro x
  obtain ⟨m, y, hy, rfl⟩ := Away.mk_surjective ℬ
    ((hypHom R n).map_mem (ProjSpace.X_mem_one R (n + 1) i)) x
  refine ⟨Away.mk 𝒜 (ProjSpace.X_mem_one R (n + 1) i) m (hypSec R n y)
    ((hypSec R n).map_mem hy), ?_⟩
  rw [Away.map_mk]
  apply HomogeneousLocalization.val_injective
  simp only [Away.val_mk, hypHom_hypSec]
  rfl

/-- The hyperplane embedding is a closed immersion. Registered as an instance. -/
instance isClosedImmersion_hyp : IsClosedImmersion (hyp R n) := by
  let 𝒰 := (ProjSpace.affineOpenCover R (n + 1)).openCover
  refine IsZariskiLocalAtTarget.of_openCover 𝒰 fun i ↦ ?_
  have hsq : IsPullback (Proj.awayι ℬ (hypHom R n (X i))
      ((hypHom R n).map_mem (ProjSpace.X_mem_one R (n + 1) i)) one_pos)
      (Spec.map (CommRingCat.ofHom (Away.map (hypHom R n) (X i)))) (hyp R n)
      (Proj.awayι 𝒜 (X i) (ProjSpace.X_mem_one R (n + 1) i) one_pos) := by
    refine (IsOpenImmersion.isPullback _ _ _ _ ?_ ?_).flip
    · exact Proj.awayι_comp_map _ _ _ _ _
    · rw [Proj.opensRange_awayι, Proj.opensRange_awayι]; rfl
  have h : IsClosedImmersion (Spec.map (CommRingCat.ofHom (Away.map (hypHom R n) (X i)))) :=
    IsClosedImmersion.spec_of_surjective _ (surjective_awayMap R n i)
  have e := hsq.isoPullback_hom_snd
  change IsClosedImmersion (pullback.snd (hyp R n) (Proj.awayι 𝒜 (X i) _ one_pos))
  rw [← e] at h
  exact (MorphismProperty.cancel_left_of_respectsIso (P := @IsClosedImmersion) _ _).mp h

end WeilConjectures.TraceFormula.ModEll.PNHc


