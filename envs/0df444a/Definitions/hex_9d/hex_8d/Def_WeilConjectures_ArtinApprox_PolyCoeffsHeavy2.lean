-- Prove2me | Definitions.hex_9d.hex_8d.Def_WeilConjectures_ArtinApprox_PolyCoeffsHeavy2
-- name    : WeilConjectures_ArtinApprox_PolyCoeffsHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:08:10.064476+00:00
-- url     : https://prove2.me/theorems/9d8dadd8-95b5-56fd-8780-c9de39c42872
-- title:
--   Approximation of algebra maps
-- statement:
--   If `APIdealBaseCoeffs A R` holds, then for every finitely presented $A$-algebra $C$, every $A$-algebra map $\tau:C\to\hat R$ and every $c$, there is $\sigma:C\to R$ with $\sigma\equiv\tau$ modulo $\mathfrak m_R^c\hat R$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.sub_mem_of_forall_X` (imported as a statement).
-- source:
--   M. Artin, Algebraic approximation of structures over complete local rings, Publ. Math. IHÉS 36 (1969), 23–58, Theorem 1.10, p. 26 (Numdam PDF p. 5). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_34.hex_d3.Thm_WeilConjectures_ArtinApprox_sub_mem_of_forall_X
import Definitions.hex_f0.hex_d6.Def_WeilConjectures_ArtinApprox_PolyCoeffs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Approximation of algebra maps -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits IsLocalRing MvPolynomial
open WeilConjectures.Etale WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u v w

section Morphisms

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [IsLocalRing R] [Algebra A R]

local notation "R̂" => AdicCompletion (maximalIdeal R) R

theorem APIdealBaseCoeffs.exists_algHom (hA : APIdealBaseCoeffs A R) {C : Type v} [CommRing C]
    [Algebra A C] [Algebra.FinitePresentation A C] (τ : C →ₐ[A] R̂) (c : ℕ) :
    ∃ σ : C →ₐ[A] R, ∀ x : C, algebraMap R R̂ (σ x) - τ x ∈
      (maximalIdeal R ^ c).map (algebraMap R R̂) := by
  obtain ⟨N, g, hg, hker⟩ := Algebra.FinitePresentation.out (R := A) (A := C)
  obtain ⟨r, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hker
  set ŷ : Fin N → R̂ := fun j ↦ τ (g (X j)) with hŷ
  have hτg : aeval ŷ = τ.comp g := MvPolynomial.algHom_ext fun j ↦ by simp [ŷ]
  have hfker : ∀ i, f i ∈ RingHom.ker g.toRingHom := fun i ↦ by
    rw [← hf]; exact Submodule.subset_span ⟨i, rfl⟩
  have hŷf : ∀ i, aeval ŷ ((f i).map (algebraMap A R)) = 0 := fun i ↦ by
    rw [aeval_map_algebraMap, hτg, AlgHom.comp_apply]
    have := hfker i
    rw [RingHom.mem_ker] at this
    change τ (g (f i)) = 0
    rw [show g (f i) = 0 from this, map_zero]
  obtain ⟨y, hy, hyc⟩ := hA N r f ŷ hŷf c
  have hy' : ∀ i, aeval y (f i) = 0 := fun i ↦ by
    rw [← aeval_map_algebraMap R]; exact hy i
  have hle : RingHom.ker g.toRingHom ≤ RingHom.ker (aeval (R := A) y).toRingHom := by
    rw [← hf, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hy' i
  let e := Ideal.quotientKerAlgEquivOfSurjective hg
  let σ : C →ₐ[A] R :=
    (Ideal.Quotient.liftₐ (RingHom.ker g.toRingHom) (aeval y) fun a ha ↦ hle ha).comp
      e.symm.toAlgHom
  have hσg : ∀ p, σ (g p) = aeval y p := by
    intro p
    have : e.symm (g p) = Ideal.Quotient.mk _ p := by
      apply e.injective
      rw [AlgEquiv.apply_symm_apply]
      rfl
    change Ideal.Quotient.liftₐ (RingHom.ker g.toRingHom) (aeval y) (fun a ha ↦ hle ha)
      (e.symm (g p)) = _
    rw [this]
    rfl
  refine ⟨σ, fun x ↦ ?_⟩
  obtain ⟨p, rfl⟩ := hg x
  have key := sub_mem_of_forall_X ((IsScalarTower.toAlgHom A R R̂).comp (σ.comp g))
    (τ.comp g) ((maximalIdeal R ^ c).map (algebraMap R R̂)) (fun j ↦ by
      simpa [hσg, ŷ] using hyc j) p
  simpa using key

end Morphisms

section Main

variable {A : Type u} [CommRing A] {R : Type u} [CommRing R] [HenselianLocalRing R] [Algebra A R]


variable {ι : Type w} {B : ι → Type u} [∀ j, CommRing (B j)] [∀ j, Algebra A (B j)]
  [∀ j, Algebra.Etale A (B j)] (φ : ∀ j, B j →ₐ[A] R)

variable {φ}

end Main

end WeilConjectures.ArtinApprox


