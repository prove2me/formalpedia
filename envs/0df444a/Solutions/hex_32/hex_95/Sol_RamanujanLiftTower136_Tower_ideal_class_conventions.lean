-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.ideal_class_conventions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:41:37.032527+00:00
-- url     : https://prove2.me/submissions/7b3b6e26-7690-4d37-80cd-8c20aa9c150a

import Definitions.hex_cc.hex_41.Def_RLT136_LibA

namespace RamanujanLiftTower136.Tower.IC136
open RamanujanLiftTower136.Tower

theorem equiv_refl (I : Set D) : idealEquivalent I I :=
  ⟨1, by ext a; simp⟩

theorem equiv_symm (I J : Set D) (h : idealEquivalent I J) : idealEquivalent J I := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨x⁻¹, ?_⟩
  ext a; constructor
  · intro ha; exact ⟨(x : D) * a, ⟨a, ha, rfl⟩, by simp [← mul_assoc]⟩
  · rintro ⟨b, ⟨c, hc, rfl⟩, rfl⟩; simpa [← mul_assoc] using hc

theorem equiv_trans (I J K : Set D) (h1 : idealEquivalent I J) (h2 : idealEquivalent J K) :
    idealEquivalent I K := by
  obtain ⟨x, rfl⟩ := h1; obtain ⟨y, rfl⟩ := h2
  refine ⟨y * x, ?_⟩
  ext a; simp [Set.mem_image, mul_assoc]

theorem leftOrder_one (I : Set D) : (1 : D) ∈ leftOrder I := fun y hy => by simpa using hy

theorem leftOrder_mul (I : Set D) (x y : D) (hx : x ∈ leftOrder I) (hy : y ∈ leftOrder I) :
    x * y ∈ leftOrder I := fun z hz => by rw [mul_assoc]; exact hx _ (hy z hz)

theorem leftOrder_add (I : Set D) (hI : fullLattice I) (x y : D) (hx : x ∈ leftOrder I)
    (hy : y ∈ leftOrder I) : x + y ∈ leftOrder I := by
  obtain ⟨L, hL, -, -⟩ := hI
  intro z hz
  rw [add_mul]
  have h1 := hx z hz; have h2 := hy z hz
  rw [← hL] at h1 h2 ⊢
  exact L.add_mem h1 h2

theorem leftOrder_translate (I : Set D) (x : Dˣ) :
    leftOrder ((fun a => (x : D) * a) '' I) =
      (fun a => (x : D) * a * ((x⁻¹ : Dˣ) : D)) '' leftOrder I := by
  ext b; constructor
  · intro hb
    refine ⟨((x⁻¹ : Dˣ) : D) * b * x, ?_, by simp [mul_assoc]⟩
    intro y hy
    obtain ⟨c, hc, hc'⟩ := hb ((x : D) * y) ⟨y, hy, rfl⟩
    have : ((x⁻¹ : Dˣ) : D) * b * x * y = c := by
      have := congrArg (fun z => ((x⁻¹ : Dˣ) : D) * z) hc'
      simp only [← mul_assoc, Units.inv_mul, one_mul] at this
      rw [this]
    rw [this]; exact hc
  · rintro ⟨c, hc, rfl⟩ z ⟨y, hy, rfl⟩
    refine ⟨c * y, hc y hy, ?_⟩
    simp [mul_assoc]

theorem idealNorm_translate (I : Set D) (x : D) :
    idealNorm ((fun a => x * a) '' I) = (idealNorm I).map (LinearMap.mulLeft OF (nrd x)) := by
  unfold idealNorm
  rw [Submodule.map_span, Set.image_image, Set.image_image]
  congr 1
  ext c; simp [nrd_mul'']

end RamanujanLiftTower136.Tower.IC136

open RamanujanLiftTower136.Tower in
theorem solution :
    (∀ I : Set D, idealEquivalent I I) ∧
    (∀ I J : Set D, idealEquivalent I J → idealEquivalent J I) ∧
    (∀ I J K : Set D, idealEquivalent I J → idealEquivalent J K → idealEquivalent I K) ∧
    (∀ I : Set D, (1 : D) ∈ leftOrder I ∧ ∀ x ∈ leftOrder I, ∀ y ∈ leftOrder I, x * y ∈ leftOrder I) ∧
    (∀ I : Set D, fullLattice I → ∀ x ∈ leftOrder I, ∀ y ∈ leftOrder I, x + y ∈ leftOrder I) ∧
    (∀ (I : Set D) (x : Dˣ), leftOrder ((fun a => (x : D) * a) '' I) =
      (fun a => (x : D) * a * ((x⁻¹ : Dˣ) : D)) '' leftOrder I) ∧
    (∀ (I : Set D) (x : D),
      idealNorm ((fun a => x * a) '' I) = (idealNorm I).map (LinearMap.mulLeft OF (nrd x))) := by
  open RamanujanLiftTower136.Tower.IC136 in
  exact ⟨equiv_refl, equiv_symm, equiv_trans,
    fun I => ⟨leftOrder_one I, fun x hx y hy => leftOrder_mul I x y hx hy⟩,
    fun I hI x hx y hy => leftOrder_add I hI x y hx hy, leftOrder_translate, idealNorm_translate⟩
