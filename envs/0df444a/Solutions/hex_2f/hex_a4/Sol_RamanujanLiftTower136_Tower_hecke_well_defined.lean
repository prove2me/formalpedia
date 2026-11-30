-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.hecke_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:16:44.072451+00:00
-- url     : https://prove2.me/submissions/f3977f70-5104-4be4-8cfc-70e40ec559a0

import Definitions.hex_2a.hex_5a.Def_RLT136_LibF

namespace RamanujanLiftTower136.Tower.HW136
open Classical QuadraticAlgebra IsDedekindDomain
open scoped Quaternion

lemma pa_nrd_one : nrd (1 : D) = 1 := by simp [nrd]

lemma pa_nrd_unit_ne (z : Dˣ) : nrd (z : D) ≠ 0 := by
  intro h
  have := nrd_mul'' (z : D) ((z⁻¹ : Dˣ) : D)
  rw [Units.mul_inv, h, zero_mul, pa_nrd_one] at this
  exact one_ne_zero this

lemma pa_mulLeft_injective (z : Dˣ) : Function.Injective (fun a : D => (z : D) * a) :=
  (Units.isUnit z).mul_right_injective

lemma pa_image_inv (z : Dˣ) (S : Set D) :
    (fun a => ((z⁻¹ : Dˣ) : D) * a) '' ((fun a => (z : D) * a) '' S) = S := by
  rw [LC.lc1_image_mul, Units.inv_mul]; simp

lemma pa_lp_mulLeft (A : Set D) (z : Dˣ) (J : Set D) (h : locallyPrincipal A J) :
    locallyPrincipal A ((fun a => (z : D) * a) '' J) := by
  obtain ⟨⟨hfull, hr⟩, hloc⟩ := h
  refine ⟨⟨LC.lc1_fullLattice_mulLeft z J hfull, ?_⟩, fun R => ?_⟩
  · rintro _ ⟨i, hi, rfl⟩ a ha
    exact ⟨i * a, hr i hi a ha, by simp [mul_assoc]⟩
  · obtain ⟨x, hx⟩ := hloc R
    refine ⟨LC.locU R z * x, ?_⟩
    rw [LC.completed_mulLeft, hx, LC.lc1_image_mul]; rfl

lemma pa_lp_mulLeft_iff (A : Set D) (z : Dˣ) (J : Set D) :
    locallyPrincipal A ((fun a => (z : D) * a) '' J) ↔ locallyPrincipal A J := by
  refine ⟨fun h => ?_, pa_lp_mulLeft A z J⟩
  have := pa_lp_mulLeft A z⁻¹ _ h
  rwa [pa_image_inv] at this

lemma pa_completed_mulLeft_iff (z : Dˣ) (I J : Set D) (R : Place) :
    completed ((fun a => (z : D) * a) '' J) R = completed ((fun a => (z : D) * a) '' I) R ↔
      completed J R = completed I R := by
  rw [LC.completed_mulLeft, LC.completed_mulLeft]
  exact (Set.image_injective.2 (Units.isUnit (LC.locU R z)).mul_right_injective).eq_iff

lemma pa_idealNorm_mulLeft (z : Dˣ) (S : Set D) :
    idealNorm ((fun a => (z : D) * a) '' S) = Submodule.span OF {nrd (z : D)} * idealNorm S := by
  unfold idealNorm
  rw [Submodule.span_mul_span, Set.singleton_mul, Set.image_image, Set.image_image]
  simp only [nrd_mul'']

lemma pa_span_cancel (c : F) (hc : c ≠ 0) (X Y : Submodule OF F) :
    Submodule.span OF {c} * X = Submodule.span OF {c} * Y ↔ X = Y := by
  refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
  have := congrArg (fun T => Submodule.span OF {c⁻¹} * T) h
  simp only [← mul_assoc, Submodule.span_mul_span, Set.singleton_mul_singleton,
    inv_mul_cancel₀ hc, ← Submodule.one_eq_span, one_mul] at this
  exact this


open Classical QuadraticAlgebra IsDedekindDomain Topology
open scoped Quaternion


theorem neighbor_mulLeft (p n : ℕ) (z : Dˣ) (I J : Set D) :
    primeNeighbor p (levelOrder n) ((fun a => (z : D) * a) '' I) ((fun a => (z : D) * a) '' J) ↔
      primeNeighbor p (levelOrder n) I J := by
  unfold primeNeighbor
  refine and_congr (pa_lp_mulLeft_iff _ _ _) (and_congr
    (Set.image_subset_image_iff (pa_mulLeft_injective z)) (and_congr
      (forall_congr' fun R => imp_congr_right fun _ => pa_completed_mulLeft_iff z I J R) ?_))
  rw [pa_idealNorm_mulLeft, pa_idealNorm_mulLeft,
    show idealAsModule (P p) * (Submodule.span OF {nrd (z : D)} * idealNorm I) =
      Submodule.span OF {nrd (z : D)} * (idealAsModule (P p) * idealNorm I) from mul_left_comm _ _ _]
  exact pa_span_cancel _ (pa_nrd_unit_ne z) _ _



theorem idealEquivalent_equiv : Equivalence idealEquivalent := by
  refine ⟨fun I => ⟨1, by simp⟩, fun {I J} h => ?_, fun {I J K} h1 h2 => ?_⟩
  · obtain ⟨z, rfl⟩ := h
    exact ⟨z⁻¹, (pa_image_inv z I).symm⟩
  · obtain ⟨z, rfl⟩ := h1
    obtain ⟨w, rfl⟩ := h2
    refine ⟨w * z, ?_⟩
    rw [Set.image_image]; simp [mul_assoc]

/-- Changing the representative `I ↦ zI` bijects the `P`-neighbors by `J ↦ zJ`, preserving classes. -/
def neighbors_equiv (p n : ℕ) (z : Dˣ) (I : Set D) :
    {J : Set D // primeNeighbor p (levelOrder n) I J} ≃
      {J : Set D // primeNeighbor p (levelOrder n) ((fun a => (z : D) * a) '' I) J} where
  toFun J := ⟨(fun a => (z : D) * a) '' J.1, (neighbor_mulLeft p n z I J.1).2 J.2⟩
  invFun J := ⟨(fun a => ((z⁻¹ : Dˣ) : D) * a) '' J.1, by
    have := (neighbor_mulLeft p n z⁻¹ ((fun a => (z : D) * a) '' I) J.1).2 J.2
    rwa [pa_image_inv] at this⟩
  left_inv J := by ext1; exact pa_image_inv z J.1
  right_inv J := by
    ext1
    have := pa_image_inv z⁻¹ J.1
    simpa using this

theorem idealClass_mulLeft (z : Dˣ) (J : Set D) :
    idealClass ((fun a => (z : D) * a) '' J) = idealClass J :=
  (Quot.sound ⟨z, rfl⟩).symm

/-- The Hecke operator `T_P` does not depend on the chosen representative of the class. -/
theorem hecke_well_defined (p n : ℕ) (h : IdealClass → ℂ) (I : Set D) :
    hecke p (levelOrder n) h (idealClass I) =
      ∑ᶠ J : {J : Set D // primeNeighbor p (levelOrder n) I J}, h (idealClass J.1) := by
  unfold hecke
  have hrel : idealEquivalent I (Quot.out (idealClass I)) := by
    have h1 : Quot.mk idealEquivalent (Quot.out (idealClass I)) = Quot.mk idealEquivalent I :=
      Quot.out_eq _
    have := (Equivalence.eqvGen_iff idealEquivalent_equiv).mp (Quot.eqvGen_exact h1)
    exact idealEquivalent_equiv.symm this
  obtain ⟨z, hz⟩ := hrel
  rw [hz]
  symm
  refine finsum_eq_of_bijective (neighbors_equiv p n z I) (neighbors_equiv p n z I).bijective ?_
  intro J
  show h (idealClass J.1) = h (idealClass ((fun a => (z : D) * a) '' J.1))
  rw [idealClass_mulLeft]

end RamanujanLiftTower136.Tower.HW136

open RamanujanLiftTower136.Tower in
theorem solution :
    ∀ (p n : ℕ) (h : IdealClass → ℂ) (I : Set D),
      hecke p (levelOrder n) h (idealClass I) =
        ∑ᶠ J : {J : Set D // primeNeighbor p (levelOrder n) I J}, h (idealClass J.1) :=
  RamanujanLiftTower136.Tower.HW136.hecke_well_defined
