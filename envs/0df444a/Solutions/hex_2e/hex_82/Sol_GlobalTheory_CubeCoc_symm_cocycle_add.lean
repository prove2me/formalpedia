-- Prove2me | solution 1 for GlobalTheory.CubeCoc.symm_cocycle_add
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-13T04:49:54.432036+00:00
-- url     : https://prove2.me/submissions/e47d51aa-d764-43fe-8cbe-5ee0db79f9e7

import Mathlib
noncomputable section
open NumberField Matrix

theorem solution (X : Type) [AddCommGroup X] [Module.Free ℤ X] (A : Type) [AddCommGroup A]
    (f : X → X → A) (hs : ∀ a b, f a b = f b a)
    (hc : ∀ a b c, f (a + b) c + f a b = f a (b + c) + f b c) :
    ∃ g : X → A, ∀ a b, f a b = g (a + b) - g a - g b := by
  have key : ∀ f : X → X → A, (∀ a b, f a b = f b a) →
      (∀ a b c, f (a + b) c + f a b = f a (b + c) + f b c) → f 0 0 = 0 →
      ∃ g : X → A, ∀ a b, f a b = g (a + b) - g a - g b := by
    intro f hs hc h00
    have h0 : ∀ y, f 0 y = 0 := by
      intro y
      have := hc 0 0 y
      simp only [add_zero, zero_add, h00] at this
      have h2 : f 0 y + f 0 y - f 0 y = 0 := by
        rw [← this]; abel
      simpa using h2
    have ext : ∀ p q : (_ : X) × A, p.1 = q.1 → p.2 = q.2 → p = q := by
      rintro ⟨a, b⟩ ⟨c, d⟩ h1 h2
      simp only at h1 h2
      subst h1 h2
      rfl
    letI : Add ((_ : X) × A) := ⟨fun p q => ⟨p.1 + q.1, p.2 + q.2 + f p.1 q.1⟩⟩
    letI : Zero ((_ : X) × A) := ⟨⟨0, 0⟩⟩
    letI : Neg ((_ : X) × A) := ⟨fun p => ⟨-p.1, -p.2 - f p.1 (-p.1)⟩⟩
    letI : AddCommGroup ((_ : X) × A) :=
    { 
      add_assoc := by
        rintro ⟨x, a⟩ ⟨y, b⟩ ⟨z, c⟩
        refine ext _ _ ?_ ?_
        · exact add_assoc x y z
        · show a + b + f x y + c + f (x + y) z = a + (b + c + f y z) + f x (y + z)
          have h2 : f (x+y) z + f x y - (f x (y+z) + f y z) = 0 := sub_eq_zero.2 (hc x y z)
          rw [← sub_eq_zero, ← h2]; abel
      zero_add := by
        rintro ⟨x, a⟩
        refine ext _ _ ?_ ?_
        · exact zero_add x
        · show 0 + a + f 0 x = a
          rw [h0]; simp
      add_zero := by
        rintro ⟨x, a⟩
        refine ext _ _ ?_ ?_
        · exact add_zero x
        · show a + 0 + f x 0 = a
          rw [hs, h0]; simp
      neg_add_cancel := by
        rintro ⟨x, a⟩
        refine ext _ _ ?_ ?_
        · exact neg_add_cancel x
        · show -a - f x (-x) + a + f (-x) x = 0
          rw [hs (-x) x]; abel
      add_comm := by
        rintro ⟨x, a⟩ ⟨y, b⟩
        refine ext _ _ ?_ ?_
        · exact add_comm x y
        · show a + b + f x y = b + a + f y x
          rw [hs x y]; abel
      nsmul := nsmulRec
      zsmul := zsmulRec }
    let φ : ((_ : X) × A) →ₗ[ℤ] X :=
      (AddMonoidHom.mk' (fun p : (_ : X) × A => p.1) (fun p q => rfl)).toIntLinearMap
    have hφ : Function.Surjective φ := fun x => ⟨⟨x, 0⟩, rfl⟩
    obtain ⟨h, hh⟩ := Module.projective_lifting_property φ LinearMap.id hφ
    have hfst : ∀ x, (h x).1 = x := fun x => LinearMap.congr_fun hh x
    refine ⟨fun x => (h x).2, fun a b => ?_⟩
    have e := congrArg Sigma.snd (map_add h a b)
    have e2 : (h (a + b)).2 = (h a).2 + (h b).2 + f (h a).1 (h b).1 := e
    rw [hfst, hfst] at e2
    show f a b = (h (a + b)).2 - (h a).2 - (h b).2
    rw [e2]; abel
  obtain ⟨g, hg⟩ := key (fun a b => f a b - f 0 0) (fun a b => by simp [hs a b]) (by
    intro a b c
    have h2 : f (a+b) c + f a b - (f a (b+c) + f b c) = 0 := sub_eq_zero.2 (hc a b c)
    rw [← sub_eq_zero, ← h2]; abel) (by simp)
  refine ⟨fun x => g x - f 0 0, fun a b => ?_⟩
  have := hg a b
  simp only at this ⊢
  have h3 : f a b = g (a + b) - g a - g b + f 0 0 := by
    exact eq_add_of_sub_eq this
  rw [h3]; abel
