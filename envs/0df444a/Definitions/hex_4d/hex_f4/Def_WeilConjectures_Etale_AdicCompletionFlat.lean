-- Prove2me | Definitions.hex_4d.hex_f4.Def_WeilConjectures_Etale_AdicCompletionFlat
-- name    : WeilConjectures_Etale_AdicCompletionFlat
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:25.155132+00:00
-- url     : https://prove2.me/theorems/4df4a2e0-fa8b-51b8-9561-f9ae69cd4e4f
-- title:
--   Adic completion of a ring for a finitely generated ideal, and flatness tested on finitely many elements
-- statement:
--   Let $J\subseteq S$ be a finitely generated ideal and $\hat S$ the $J$-adic completion.
--   - Every element of $\hat S$ is congruent to an element of $S$ modulo $J^m\hat S$; an element of $S$ whose image lies in $J^m\hat S$ lies in $J^m$; $\hat S$ is complete for $J\hat S$.
--   - If the image of $J$ lies in the Jacobson radical of $S$, so does its extension along a ring map with this property.
--   - Flatness criterion: if for every finite family $s$ in $S$ there is a ring $B$ with $\psi:B\to S$ hitting $s$ and $B\to S\to T$ flat, then $T$ is flat over $S$.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RingHom.Flat
import Definitions.hex_b4.hex_98.Def_WeilConjectures_Etale_HomogeneousInitialForms

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Adic completion of a ring for a finitely generated ideal, and flatness tested on finitely many elements -/

noncomputable section

open scoped TensorProduct

namespace WeilConjectures.Etale.HenselNoeth

universe u

lemma pi_mem_smul_top {T : Type u} [CommRing T] {l : ℕ} (K : Ideal T) (v : Fin l → T)
    (hv : ∀ i, v i ∈ K) : v ∈ K • (⊤ : Submodule T (Fin l → T)) := by
  classical
  rw [pi_eq_sum_univ v]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem_smul (hv i) Submodule.mem_top

section Completion

open AdicCompletion

variable {S : Type u} [CommRing S] (J : Ideal S)

theorem adic_exists_sub_mem (hJ : J.FG) (m : ℕ) (t : AdicCompletion J S) :
    ∃ s : S, t - algebraMap S (AdicCompletion J S) s ∈
      J.map (algebraMap S (AdicCompletion J S)) ^ m := by
  obtain ⟨s, hs⟩ := Submodule.Quotient.mk_surjective _ (eval J S m t)
  refine ⟨s, ?_⟩
  have hker : t - algebraMap S (AdicCompletion J S) s ∈ (J ^ m • ⊤ : Submodule S _) := by
    rw [pow_smul_top_eq_ker_eval hJ, LinearMap.mem_ker, map_sub, AdicCompletion.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply, eval_of, ← hs, Submodule.mkQ_apply, sub_self]
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at hker
  rwa [Ideal.map_pow] at hker

theorem mem_pow_of_algebraMap_adic (m : ℕ) (s : S)
    (h : algebraMap S (AdicCompletion J S) s ∈ J.map (algebraMap S (AdicCompletion J S)) ^ m) :
    s ∈ J ^ m := by
  have h' := Ideal.mem_map_of_mem (evalₐ J m : AdicCompletion J S →+* S ⧸ J ^ m) h
  have hcomp : (evalₐ J m : AdicCompletion J S →+* S ⧸ J ^ m).comp
      (algebraMap S (AdicCompletion J S)) = Ideal.Quotient.mk (J ^ m) :=
    RingHom.ext fun x ↦ evalₐ_of J m x
  rw [Ideal.map_pow, Ideal.map_map, hcomp, ← Ideal.map_pow, Ideal.map_quotient_self,
    Ideal.mem_bot] at h'
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  exact (evalₐ_of J m s).symm.trans h'

theorem isAdicComplete_adicCompletion (hJ : J.FG) :
    IsAdicComplete (J.map (algebraMap S (AdicCompletion J S))) (AdicCompletion J S) :=
  AdicCompletion.isAdicComplete_self J hJ

lemma map_algebraMap_le_jacobson (hJ : J.FG) :
    J.map (algebraMap S (AdicCompletion J S)) ≤ Ideal.jacobson ⊥ :=
  have := isAdicComplete_adicCompletion J hJ
  IsAdicComplete.le_jacobson_bot _

end Completion

theorem flat_of_forall_fin {S T : Type u} [CommRing S] [CommRing T] [Algebra S T]
    (h : ∀ (l : ℕ) (s : Fin l → S), ∃ (B : Type u) (_ : CommRing B) (ψ : B →+* S)
      (b : Fin l → B), (∀ i, ψ (b i) = s i) ∧ ((algebraMap S T).comp ψ).Flat) :
    Module.Flat S T := by
  refine Module.Flat.of_forall_isTrivialRelation fun {l f x} hrel ↦ ?_
  obtain ⟨B, _, ψ, b, hb, hflat⟩ := h l f
  let : Algebra B T := ((algebraMap S T).comp ψ).toAlgebra
  have : Module.Flat B T := hflat
  have hsm : ∀ (c : B) (t : T), c • t = ψ c • t := fun c t ↦ by
    rw [Algebra.smul_def, Algebra.smul_def]
    rfl
  have hrel' : ∑ i, b i • x i = 0 := by simpa only [hsm, hb] using hrel
  obtain ⟨k, a, y, hxy, hba⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel'
  refine ⟨k, fun i j ↦ ψ (a i j), y, fun i ↦ ?_, fun j ↦ ?_⟩
  · rw [hxy i]
    simp only [hsm]
  · have := congrArg ψ (hba j)
    simpa only [map_sum, map_mul, map_zero, hb] using this

variable {S : Type u} [CommRing S] (J : Ideal S)

end WeilConjectures.Etale.HenselNoeth


