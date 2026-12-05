-- Prove2me | solution 1 for WeilConjectures.Etale.IntLim.exists_etale_split_unit_integral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:44:13.617331+00:00
-- url     : https://prove2.me/submissions/8b26a8cd-63bd-4e02-8caf-a420ccce8e49

import Mathlib
import Definitions.hex_a1.hex_d1.Def_WeilConjectures_Etale_IntegralFilteredColimit
import Theorems.hex_62.hex_4a.Thm_WeilConjectures_Etale_ColimDescent_exists_standardEtalePair_lift_of_isColimit
import Theorems.hex_f5.hex_2e.Thm_WeilConjectures_Etale_ProLim_exists_standardEtale_nbhd
import Theorems.hex_7a.hex_27.Thm_WeilConjectures_Etale_exists_etale_split_unit

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.IntLim.exists_etale_split_unit_integral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct Polynomial

namespace WeilConjectures.Etale.IntLim

set_option backward.isDefEq.respectTransparency.types false

universe u v

section Split

attribute [local instance] Algebra.TensorProduct.rightAlgebra

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]

set_option maxHeartbeats 1600000 in
set_option backward.isDefEq.respectTransparency false in

/-- Splitting étale algebras over an integral algebra after an étale extension of the base -/
theorem _root_.solution [Algebra.IsIntegral A B] {Ω : Type v} [Field Ω]
    [IsSepClosed Ω] [Algebra A Ω]
    (C : Ideal B → Type u) [∀ q, CommRing (C q)] [∀ q, Algebra B (C q)]
    [∀ q, Algebra.Etale B (C q)] (Q : ∀ q, Ideal (C q))
    (hQ : ∀ q : Ideal B, q.IsPrime → (Q q).IsPrime ∧ (Q q).comap (algebraMap B (C q)) = q) :
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra.Etale A A')
      (_ : A' →ₐ[A] Ω) (n : ℕ) (q : Fin n → Ideal B)
      (h : Fin n → A' ⊗[A] B) (σ : ∀ i, C (q i) →+* Localization.Away (h i)),
      (∀ i, (q i).IsPrime) ∧
      (∀ i, (σ i).comp (algebraMap B (C (q i))) = (algebraMap (A' ⊗[A] B) _).comp
        (algebraMap B (A' ⊗[A] B))) ∧
      (∀ i j, i ≠ j → h i * h j = 0) ∧
      Ideal.span (Set.range h) = ⊤ := by
  classical
  by_cases hB : Subsingleton B
  · refine ⟨A, inferInstance, inferInstance, inferInstance, Algebra.ofId A Ω, 0, Fin.elim0,
      Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, ?_⟩
    have := subsingleton_tensor_of_subsingleton (A := A) (B := B) A
    exact Subsingleton.elim _ _
  have : Nontrivial B := not_subsingleton_iff_nontrivial.mp hB

  have h1 : ∀ p : PrimeSpectrum B, ∃ (P : StandardEtalePair B) (β : C p.asIdeal →+* P.Ring),
      β.comp (algebraMap B _) = algebraMap B P.Ring ∧
        ∃ 𝔭 : Ideal P.Ring, 𝔭.IsPrime ∧ 𝔭.comap (algebraMap B P.Ring) = p.asIdeal := by
    intro p
    have := (hQ p.asIdeal p.isPrime).1
    obtain ⟨P, β, hβ, 𝔭, h𝔭, h𝔭q⟩ := ProLim.exists_standardEtale_nbhd
      (algebraMap B (C p.asIdeal)) (RingHom.etale_algebraMap.mpr inferInstance) (Q p.asIdeal)
    refine ⟨P, β, hβ, 𝔭, h𝔭, ?_⟩
    have e : 𝔭.comap (β.comp (algebraMap B _)) = p.asIdeal := by
      rw [← Ideal.comap_comap, h𝔭q, (hQ _ p.isPrime).2]
    rwa [hβ] at e
  choose P β hβ 𝔭 h𝔭 h𝔭c using h1

  let O : PrimeSpectrum B → Set (PrimeSpectrum B) := fun p ↦
    Set.range (PrimeSpectrum.comap (algebraMap B (P p).Ring))
  have hO : ∀ p, IsOpen (O p) := fun p ↦
    PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation.isOpen_range
  have hpO : ∀ p, p ∈ O p := fun p ↦ ⟨⟨𝔭 p, h𝔭 p⟩, PrimeSpectrum.ext (h𝔭c p)⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover O hO
    (fun p _ ↦ Set.mem_iUnion.2 ⟨p, hpO p⟩)

  have h3 : ∀ p : PrimeSpectrum B, ∃ (s : Finset B) (Q₀ : StandardEtalePair (stg A s)),
      Q₀.f.map (stg A s).val.toRingHom = (P p).f ∧ Q₀.g.map (stg A s).val.toRingHom = (P p).g :=
    fun p ↦ WeilConjectures.Etale.ColimDescent.exists_standardEtalePair_lift_of_isColimit (isColimitStg A) (P p)
  choose s₀ Q₀ hQf hQg using h3
  let S : Finset B := t.sup s₀
  have hle : ∀ p ∈ t, stg A (s₀ p) ≤ stg A S := fun p hp ↦ stg_mono A (Finset.le_sup hp)
  let ιS : stg A S →+* B := (stg A S).val.toRingHom

  let Q' : t → StandardEtalePair (stg A S) := fun p ↦
    (Q₀ p).map (Subalgebra.inclusion (hle p.1 p.2)).toRingHom
  have hQ'f : ∀ p : t, (Q' p).f.map ιS = (P p).f := by
    intro p
    rw [← hQf p, StandardEtalePair.map_f, Polynomial.map_map]
    rfl
  have hQ'g : ∀ p : t, (Q' p).g.map ιS = (P p).g := by
    intro p
    rw [← hQg p, StandardEtalePair.map_g, Polynomial.map_map]
    rfl

  have hμf : ∀ p : t, eval₂ ((algebraMap B (P p).Ring).comp ιS) (P p).X (Q' p).f = 0 := by
    intro p
    rw [← Polynomial.eval₂_map, hQ'f]
    exact ProLim.eval₂_X_f _
  have hμg : ∀ p : t, IsUnit (eval₂ ((algebraMap B (P p).Ring).comp ιS) (P p).X (Q' p).g) := by
    intro p
    rw [← Polynomial.eval₂_map, hQ'g]
    exact ProLim.isUnit_eval₂_X_g _
  let μ : ∀ p : t, (Q' p).Ring →+* (P p).Ring := fun p ↦
    ProLim.pairLift (Q' p) ((algebraMap B (P p).Ring).comp ιS) (P p).X (hμf p) (hμg p)
  have hμ : ∀ p : t, (μ p).comp (algebraMap (stg A S) (Q' p).Ring) =
      (algebraMap B (P p).Ring).comp ιS := fun p ↦ ProLim.pairLift_comp _ _ _ _ _

  have hint : Algebra.IsIntegral (stg A S) B := Algebra.IsIntegral.tower_top A
  have hne : Nonempty t := by
    obtain ⟨x⟩ := (inferInstance : Nonempty (PrimeSpectrum B))
    have := ht (Set.mem_univ x)
    simp only [Set.mem_iUnion] at this
    obtain ⟨p, hp, -⟩ := this
    exact ⟨⟨p, hp⟩⟩
  let p₀ : t := hne.some
  have h4 : ∀ q' : Ideal (stg A S), ∃ (p : t) (𝔓 : Ideal (P p).Ring), q'.IsPrime →
      𝔓.IsPrime ∧ (𝔓.comap (algebraMap B _)).comap ιS = q' := by
    intro q'
    by_cases hq : q'.IsPrime
    · obtain ⟨qt, -, hqt, hqtc⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := B) q' ⊥ (by
        intro x hx
        have : ιS x = 0 := hx
        rw [show x = 0 from Subtype.ext this]
        exact q'.zero_mem)
      have := ht (Set.mem_univ ⟨qt, hqt⟩)
      simp only [Set.mem_iUnion] at this
      obtain ⟨p, hp, 𝔓, h𝔓⟩ := this
      refine ⟨⟨p, hp⟩, 𝔓.asIdeal, fun _ ↦ ⟨𝔓.isPrime, ?_⟩⟩
      have := congrArg PrimeSpectrum.asIdeal h𝔓
      change 𝔓.asIdeal.comap (algebraMap B (P p).Ring) = qt at this
      rw [this]
      exact hqtc
    · exact ⟨p₀, ⊥, fun h ↦ absurd h hq⟩
  choose κ 𝔓' h𝔓' using h4
  let C' : Ideal (stg A S) → Type u := fun q' ↦ (Q' (κ q')).Ring
  let _ : ∀ q', Algebra A (C' q') := fun q' ↦
    ((algebraMap (stg A S) (C' q')).comp (algebraMap A (stg A S))).toAlgebra
  have : ∀ q', IsScalarTower A (stg A S) (C' q') := fun q' ↦
    IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  let Q'' : ∀ q', Ideal (C' q') := fun q' ↦ (𝔓' q').comap (μ (κ q'))
  have hQ'' : ∀ q' : Ideal (stg A S), q'.IsPrime →
      q'.comap (algebraMap A (stg A S)) = RingHom.ker (algebraMap A Ω) →
        (Q'' q').IsPrime ∧ (Q'' q').comap (algebraMap (stg A S) (C' q')) = q' := by
    intro q' hq _
    obtain ⟨h𝔓p, h𝔓c⟩ := h𝔓' q' hq
    refine ⟨Ideal.comap_isPrime _ _, ?_⟩
    change ((𝔓' q').comap (μ (κ q'))).comap (algebraMap (stg A S) (Q' (κ q')).Ring) = q'
    rw [Ideal.comap_comap, hμ, ← Ideal.comap_comap]
    exact h𝔓c

  obtain ⟨A', _, _, _, φ, n, qs, h, σ, hqs, hσ, hdisj, hspan, -⟩ :=
    exists_etale_split_unit (A := A) (B := stg A S) (Ω := Ω) C' Q'' hQ''

  let θ : A' ⊗[A] stg A S →ₐ[A] A' ⊗[A] B :=
    Algebra.TensorProduct.map (AlgHom.id A A') (stg A S).val
  have hθ : ∀ x : stg A S, θ (algebraMap (stg A S) (A' ⊗[A] stg A S) x) =
      algebraMap B (A' ⊗[A] B) (ιS x) := by
    intro x
    change θ ((1 : A') ⊗ₜ x) = (1 : A') ⊗ₜ (x : B)
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  let h' : Fin n → A' ⊗[A] B := fun i ↦ θ (h i)
  let am : ∀ i, Localization.Away (h i) →+* Localization.Away (h' i) := fun i ↦
    Localization.awayMap θ.toRingHom (h i)
  have ham : ∀ i, (am i).comp (algebraMap (A' ⊗[A] stg A S) (Localization.Away (h i))) =
      (algebraMap (A' ⊗[A] B) (Localization.Away (h' i))).comp θ.toRingHom := by
    intro i
    refine RingHom.ext fun x ↦ ?_
    change Localization.awayMap θ.toRingHom (h i) (algebraMap _ _ x) = _
    rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
    rfl

  have hkey : ∀ i, ((algebraMap (A' ⊗[A] B) (Localization.Away (h' i))).comp
      (algebraMap B (A' ⊗[A] B))).comp ιS =
      (am i).comp ((σ i).comp (algebraMap (stg A S) (C' (qs i)))) := by
    intro i
    rw [hσ i, ← RingHom.comp_assoc, ham i]
    ext x
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [hθ x]
  let p' : Fin n → t := fun i ↦ κ (qs i)
  let x' : ∀ i, Localization.Away (h' i) := fun i ↦ am i (σ i (Q' (p' i)).X)
  have hfx : ∀ i, eval₂ ((algebraMap (A' ⊗[A] B) (Localization.Away (h' i))).comp
      (algebraMap B (A' ⊗[A] B))) (x' i) (P (p' i)).f = 0 := by
    intro i
    rw [← hQ'f, Polynomial.eval₂_map, hkey i]
    change eval₂ ((am i).comp ((σ i).comp (algebraMap (stg A S) (Q' (p' i)).Ring)))
      ((am i) ((σ i) (Q' (p' i)).X)) (Q' (p' i)).f = 0
    rw [← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂, ProLim.eval₂_X_f, map_zero, map_zero]
  have hgx : ∀ i, IsUnit (eval₂ ((algebraMap (A' ⊗[A] B) (Localization.Away (h' i))).comp
      (algebraMap B (A' ⊗[A] B))) (x' i) (P (p' i)).g) := by
    intro i
    rw [← hQ'g, Polynomial.eval₂_map, hkey i]
    change IsUnit (eval₂ ((am i).comp ((σ i).comp (algebraMap (stg A S) (Q' (p' i)).Ring)))
      ((am i) ((σ i) (Q' (p' i)).X)) (Q' (p' i)).g)
    rw [← Polynomial.hom_eval₂, ← Polynomial.hom_eval₂]
    exact (ProLim.isUnit_eval₂_X_g _).map _ |>.map _
  let lift : ∀ i, (P (p' i)).Ring →+* Localization.Away (h' i) := fun i ↦
    ProLim.pairLift (P (p' i)) _ (x' i) (hfx i) (hgx i)
  refine ⟨A', inferInstance, inferInstance, inferInstance, φ, n, fun i ↦ (p' i).1.asIdeal, h',
    fun i ↦ (lift i).comp (β (p' i)), fun i ↦ (p' i).1.isPrime, ?_, ?_, ?_⟩
  · intro i
    rw [RingHom.comp_assoc, hβ, ProLim.pairLift_comp]
  · intro i j hij
    change θ (h i) * θ (h j) = 0
    rw [← map_mul, hdisj i j hij, map_zero]
  · have := congrArg (Ideal.map θ.toRingHom) hspan
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at this
    exact this

end Split

end WeilConjectures.Etale.IntLim
end

end
