-- Prove2me | Definitions.hex_10.hex_f9.Def_WeilConjectures_ArtinApprox_Jacobian
-- name    : WeilConjectures_ArtinApprox_Jacobian
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-28T17:25:21.560848+00:00
-- url     : https://prove2.me/theorems/10f97086-2aef-49db-b80e-2264871cb9a9
-- title:
--   Cotangent space of a ring localized at a prime: classes of elements of the prime, spanning and relations
-- statement:
--   Let $R$ be a commutative ring and $I$ a prime ideal, $A=R_I$ with maximal ideal $\mathfrak m=IA$ and residue field $\kappa$.
--   - For $g\in I$, $g/1\in\mathfrak m$; its class in the cotangent space $\mathfrak m/\mathfrak m^2$ is `cotangentOfMem`. These classes span $\mathfrak m/\mathfrak m^2$ over $\kappa$.
--   - A relation $\sum_j a_jg_j\in\mathfrak m^2$ ($a_j\in R$, $g_j\in I$) gives $\sum_j\bar a_j[g_j]=0$ in $\mathfrak m/\mathfrak m^2$.
--   - For $R$ noetherian: elements $g_i\in I$ whose classes span $\mathfrak m/\mathfrak m^2$ generate $IA$ (Nakayama); and if $IA\subseteq JA$ for an ideal $J$, then $qI\subseteq J$ for some $q\notin I$.
--   - For $R=K[X_v]_{v\in\sigma}$, a polynomial has zero image in $\kappa$ if and only if it lies in $I$.
--
--   These are the first steps of the Jacobian criterion; its formally smooth part is in a separate file.
-- source:
--   Auxiliary statement of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Cotangent space of a ring localized at a prime: classes of elements of the prime, spanning and relations -/

noncomputable section

namespace WeilConjectures.ArtinApprox.Jacobian

open IsLocalRing MvPolynomial

universe u v

section Generic

variable {R : Type*} [CommRing R] (I : Ideal R) [I.IsPrime]

theorem algebraMap_mem_maximalIdeal_atPrime {g : R} (hg : g ∈ I) :
    algebraMap R (Localization.AtPrime I) g ∈ maximalIdeal (Localization.AtPrime I) :=
  (IsLocalization.AtPrime.to_map_mem_maximal_iff _ I g).mpr hg

/-- The class of `g / 1` in the cotangent space `𝔪/𝔪²` of `Localization.AtPrime I`, for `g ∈ I`. -/
def cotangentOfMem (g : I) : CotangentSpace (Localization.AtPrime I) :=
  (maximalIdeal (Localization.AtPrime I)).toCotangent
    ⟨algebraMap R _ g, algebraMap_mem_maximalIdeal_atPrime I g.2⟩

theorem span_range_cotangentOfMem :
    Submodule.span (ResidueField (Localization.AtPrime I)) (Set.range (cotangentOfMem I)) =
      ⊤ := by
  set A := Localization.AtPrime I
  rw [eq_top_iff]
  rintro v -
  obtain ⟨⟨a, ha⟩, rfl⟩ := (maximalIdeal A).toCotangent_surjective v
  have ha' := ha
  rw [← Localization.AtPrime.map_eq_maximalIdeal] at ha'
  obtain ⟨⟨x, t⟩, hxt⟩ := (IsLocalization.mem_map_algebraMap_iff I.primeCompl A).mp ha'
  have hax : a = IsLocalization.mk' A (1 : R) t * algebraMap R A x := by
    rw [mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one, IsLocalization.eq_mk'_iff_mul_eq]
    exact hxt
  have : (⟨a, ha⟩ : maximalIdeal A) =
      IsLocalization.mk' A (1 : R) t • (⟨algebraMap R A x, algebraMap_mem_maximalIdeal_atPrime I x.2⟩ :
        maximalIdeal A) := Subtype.ext (by simp [hax])
  rw [this, map_smul, ← algebraMap_smul (ResidueField A)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, rfl⟩)

theorem exists_not_mem_mul_mem_of_map_le [IsNoetherianRing R] (J : Ideal R)
    (hJ : I.map (algebraMap R (Localization.AtPrime I)) ≤
      J.map (algebraMap R (Localization.AtPrime I))) :
    ∃ q ∉ I, ∀ g ∈ I, q * g ∈ J := by
  classical
  set A := Localization.AtPrime I
  have hloc : ∀ g ∈ I, ∃ s ∈ I.primeCompl, s * g ∈ J := by
    intro g hg
    obtain ⟨⟨x, t⟩, hxt⟩ :=
      (IsLocalization.mem_map_algebraMap_iff I.primeCompl A).mp (hJ (Ideal.mem_map_of_mem _ hg))
    rw [← map_mul, IsLocalization.eq_iff_exists I.primeCompl A] at hxt
    obtain ⟨c, hc⟩ := hxt
    refine ⟨c * t, I.primeCompl.mul_mem c.2 t.2, ?_⟩
    have : (c : R) * t * g = c * (g * t) := by ring
    rw [this, hc]
    exact J.mul_mem_left _ x.2
  choose! S hS using hloc
  obtain ⟨G, hG⟩ := (IsNoetherian.noetherian I : I.FG)
  have hGI : ∀ g ∈ G, g ∈ I := fun g hg ↦ hG ▸ Submodule.subset_span hg
  refine ⟨∏ g ∈ G, S g, fun h ↦ ?_, fun g hg ↦ ?_⟩
  · exact (Submonoid.prod_mem I.primeCompl fun g hg' ↦ (hS g (hGI g hg')).1) h
  · let J' : Ideal R :=
      { carrier := {x | (∏ g ∈ G, S g) * x ∈ J}
        add_mem' := fun {a b} ha hb ↦ by
          simp only [Set.mem_ofPred_eq, mul_add] at ha hb ⊢; exact J.add_mem ha hb
        zero_mem' := by simp
        smul_mem' := fun c x hx ↦ by
          simp only [Set.mem_ofPred_eq, smul_eq_mul] at hx ⊢
          rw [mul_left_comm]; exact J.mul_mem_left _ hx }
    have hle : I ≤ J' := by
      rw [← hG, Submodule.span_le]
      intro x hx
      obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem S hx
      change (∏ g ∈ G, S g) * x ∈ J
      rw [hk, mul_comm (S x) k, mul_assoc]
      exact J.mul_mem_left _ (hS x (hGI x hx)).2
    exact hle hg

theorem sum_smul_cotangentOfMem_eq_zero {ι : Type*} [Fintype ι] (a : ι → R) (g : ι → I)
    (hsq : algebraMap R (Localization.AtPrime I) (∑ j, a j * g j) ∈
      maximalIdeal (Localization.AtPrime I) ^ 2) :
    ∑ j, residue (Localization.AtPrime I) (algebraMap R _ (a j)) • cotangentOfMem I (g j) = 0 := by
  have hm : ∀ j, algebraMap R (Localization.AtPrime I) (g j) ∈
      maximalIdeal (Localization.AtPrime I) := fun j ↦ algebraMap_mem_maximalIdeal_atPrime I (g j).2
  have e0 : ∀ j, residue (Localization.AtPrime I) (algebraMap R _ (a j)) • cotangentOfMem I (g j) =
      (maximalIdeal (Localization.AtPrime I)).toCotangent
        (algebraMap R (Localization.AtPrime I) (a j) • ⟨_, hm j⟩) := by
    intro j
    rw [map_smul, ← ResidueField.algebraMap_eq, algebraMap_smul]
    rfl
  simp_rw [e0]
  rw [← map_sum, Ideal.toCotangent_eq_zero]
  convert hsq using 1
  simp [Algebra.smul_def]

theorem map_span_eq_of_span_cotangentOfMem [IsNoetherianRing R] {ι : Type*} (g : ι → I)
    (hsp : Submodule.span (ResidueField (Localization.AtPrime I))
      (Set.range fun i ↦ cotangentOfMem I (g i)) = ⊤) :
    (Ideal.span (Set.range fun i ↦ (g i : R))).map (algebraMap R (Localization.AtPrime I)) =
      I.map (algebraMap R (Localization.AtPrime I)) := by
  rw [Localization.AtPrime.map_eq_maximalIdeal]
  let s : Set (maximalIdeal (Localization.AtPrime I)) := Set.range fun i ↦
    ⟨algebraMap R (Localization.AtPrime I) (g i), algebraMap_mem_maximalIdeal_atPrime I (g i).2⟩
  have himg : (maximalIdeal (Localization.AtPrime I)).toCotangent '' s =
      Set.range fun i ↦ cotangentOfMem I (g i) := by
    rw [← Set.range_comp]
    rfl
  have H := (CotangentSpace.span_image_eq_top_iff (s := s)).mp (himg ▸ hsp)
  have H2 := congrArg (Submodule.map (maximalIdeal (Localization.AtPrime I)).subtype) H
  rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype] at H2
  rw [Ideal.map_span, ← H2, ← Set.range_comp, ← Set.range_comp]
  rfl

end Generic

section Main

variable {K : Type u} [Field K] {σ : Type v} [Fintype σ]

omit [Fintype σ] in

theorem residue_algebraMap_eq_zero_iff (I : Ideal (MvPolynomial σ K)) [I.IsPrime]
    (p : MvPolynomial σ K) :
    residue (Localization.AtPrime I) (algebraMap _ _ p) = 0 ↔ p ∈ I := by
  rw [residue_eq_zero_iff]
  exact IsLocalization.AtPrime.to_map_mem_maximal_iff _ I p

end Main

end WeilConjectures.ArtinApprox.Jacobian


