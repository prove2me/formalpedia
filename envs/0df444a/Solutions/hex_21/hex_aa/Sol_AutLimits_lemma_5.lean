-- Prove2me | solution 1 for AutLimits.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T10:39:53.790532+00:00
-- url     : https://prove2.me/submissions/1a8a8665-a2fd-43b6-af65-15a14086f306

import Mathlib
import Definitions.hex_82.hex_7a.Def_AutLimits_Unitary

set_option autoImplicit false

open Matrix Pointwise

open AutLimits

namespace P2M_21aab8a6

set_option linter.unusedSectionVars false

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

lemma neg_one_pow_val_zero : (-1 : ℂ) ^ (0 : ZMod 2).val = 1 := by
  simp

lemma neg_one_pow_val_one : (-1 : ℂ) ^ (1 : ZMod 2).val = -1 := by
  rw [ZMod.val_one]
  simp

lemma dot2_add (z a b : Q → ZMod 2) : dot2 z (a + b) = dot2 z a + dot2 z b := by
  simp [dot2, mul_add, Finset.sum_add_distrib]

lemma dot2_sub (z a b : Q → ZMod 2) : dot2 z (a - b) = dot2 z a - dot2 z b := by
  simp [dot2, mul_sub, Finset.sum_sub_distrib]

lemma dot2_zero_right (z : Q → ZMod 2) : dot2 z 0 = 0 := by
  simp [dot2]

lemma dot2_zero_left (b : Q → ZMod 2) : dot2 0 b = 0 := by
  simp [dot2]

lemma pauli_mulVec (x z : Q → ZMod 2) (ψ : Ket Q → ℂ) (a : Ket Q) :
    (pauliXZ x z *ᵥ ψ) a = (-1 : ℂ) ^ (dot2 z (a - x)).val * ψ (a - x) := by
  simp only [mulVec, dotProduct, pauliXZ, Matrix.of_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (a - x)]
  · simp
  · intro b _ hb
    have : ¬ a = b + x := by
      intro h
      apply hb
      rw [h]
      simp
    simp [this]
  · simp

lemma mem_css_iff' {k : ℕ} (C : CSSCode Q k) (ψ : Ket Q → ℂ) :
    ψ ∈ cssCodespace C ↔ ∀ v ∈ C.space, pauliOp v *ᵥ ψ = ψ := by
  simp only [cssCodespace, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
    Matrix.toLin'_apply, LinearMap.id_apply, sub_eq_zero]
  constructor
  · intro h v hv
    exact h ⟨v, hv⟩
  · intro h v
    exact h v.1 v.2

/-- The codespace: support in `C_z^⊥` and constant on `C_x`-cosets. -/
lemma mem_css_iff {k : ℕ} (C : CSSCode Q k) (ψ : Ket Q → ℂ) :
    ψ ∈ cssCodespace C ↔ (∀ a, ψ a ≠ 0 → ∀ z ∈ C.cz, dot2 z a = 0) ∧
      (∀ a, ∀ x ∈ C.cx, ψ (a + x) = ψ a) := by
  rw [mem_css_iff']
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro a ha z hz
      have hv : (Sum.elim 0 z : BVec Q) ∈ C.space := by
        rw [C.space_eq]
        refine ⟨?_, ?_⟩
        · have : xPart (Sum.elim 0 z : BVec Q) = 0 := by funext i; simp [xPart]
          rw [this]; exact C.cx.zero_mem
        · have : zPart (Sum.elim 0 z : BVec Q) = z := by funext i; simp [zPart]
          rw [this]; exact hz
      have h1 := congrFun (h _ hv) a
      have hx0 : xPart (Sum.elim 0 z : BVec Q) = 0 := by funext i; simp [xPart]
      have hz0 : zPart (Sum.elim 0 z : BVec Q) = z := by funext i; simp [zPart]
      rw [pauliOp, pauli_mulVec, hx0, hz0, sub_zero] at h1
      rcases zmod2_cases (dot2 z a) with h2 | h2
      · exact h2
      · exfalso
        rw [h2, neg_one_pow_val_one] at h1
        apply ha
        have : (2 : ℂ) * ψ a = 0 := by linear_combination -h1
        simpa using this
    · intro a x hx
      have hv : (Sum.elim x 0 : BVec Q) ∈ C.space := by
        rw [C.space_eq]
        refine ⟨?_, ?_⟩
        · have : xPart (Sum.elim x 0 : BVec Q) = x := by funext i; simp [xPart]
          rw [this]; exact hx
        · have : zPart (Sum.elim x 0 : BVec Q) = 0 := by funext i; simp [zPart]
          rw [this]; exact C.cz.zero_mem
      have h1 := congrFun (h _ hv) (a + x)
      have hx0 : xPart (Sum.elim x 0 : BVec Q) = x := by funext i; simp [xPart]
      have hz0 : zPart (Sum.elim x 0 : BVec Q) = 0 := by funext i; simp [zPart]
      rw [pauliOp, pauli_mulVec, hx0, hz0, dot2_zero_left, add_sub_cancel_right,
        neg_one_pow_val_zero, one_mul] at h1
      exact h1.symm
  · rintro ⟨h1, h2⟩ v hv
    rw [C.space_eq] at hv
    obtain ⟨hx, hz⟩ := hv
    funext a
    rw [pauliOp, pauli_mulVec]
    have hsh : ψ (a - xPart v) = ψ a := by
      have := h2 (a - xPart v) (xPart v) hx
      rw [sub_add_cancel] at this
      exact this.symm
    rw [hsh]
    by_cases ha : ψ a = 0
    · rw [ha, mul_zero]
    · have hd : dot2 (zPart v) (a - xPart v) = 0 := by
        apply h1
        · rw [hsh]; exact ha
        · exact hz
      rw [hd, neg_one_pow_val_zero, one_mul]

lemma permOp_mulVec (π : Equiv.Perm Q) (ψ : Ket Q → ℂ) (a : Ket Q) :
    (permOp π *ᵥ ψ) a = ψ (a ∘ π) := by
  simp only [mulVec, dotProduct, permOp, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (a ∘ π)]
  · have : a = a ∘ ⇑π ∘ ⇑π.symm := by
      funext i
      simp
    simp only [← Function.comp_assoc] at this ⊢
    rw [if_pos (by rw [Function.comp_assoc]; exact this)]
  · intro b _ hb
    have : ¬ a = b ∘ ⇑π.symm := by
      intro h
      apply hb
      rw [h]
      funext i
      simp
    simp [this]
  · simp

lemma tensorOp_mulVec (D : Q → Op1) (hDd : ∀ i, (D i).IsDiag) (ψ : Ket Q → ℂ) (a : Ket Q) :
    (tensorOp D *ᵥ ψ) a = (∏ i, D i (a i) (a i)) * ψ a := by
  simp only [mulVec, dotProduct, tensorOp, Matrix.of_apply]
  rw [Finset.sum_eq_single a]
  · intro b _ hb
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (Ne.symm hb)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (hDd i hi), zero_mul]
  · simp

lemma diag_ne_zero (D : Op1) (hu : D ∈ unitary Op1) (hd : D.IsDiag) (x : ZMod 2) :
    D x x ≠ 0 := by
  intro h0
  have h1 := Unitary.mul_star_self_of_mem hu
  have h2 := congrFun (congrFun h1 x) x
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h2
  have : ∑ y, D x y * (star D) y x = 0 := by
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : x = y
    · subst hy
      simp [h0]
    · simp [hd hy]
  rw [this] at h2
  exact zero_ne_one h2

/-- Isotropy of a CSS code: `C_x ⊥ C_z` under the dot product. -/
lemma css_orth {k : ℕ} (C : CSSCode Q k) (x z : Q → ZMod 2) (hx : x ∈ C.cx) (hz : z ∈ C.cz) :
    dot2 z x = 0 := by
  have hu : (Sum.elim x 0 : BVec Q) ∈ C.space := by
    rw [C.space_eq]
    refine ⟨?_, ?_⟩
    · have : xPart (Sum.elim x 0 : BVec Q) = x := by funext i; simp [xPart]
      rw [this]; exact hx
    · have : zPart (Sum.elim x 0 : BVec Q) = 0 := by funext i; simp [zPart]
      rw [this]; exact C.cz.zero_mem
  have hv : (Sum.elim 0 z : BVec Q) ∈ C.space := by
    rw [C.space_eq]
    refine ⟨?_, ?_⟩
    · have : xPart (Sum.elim 0 z : BVec Q) = 0 := by funext i; simp [xPart]
      rw [this]; exact C.cx.zero_mem
    · have : zPart (Sum.elim 0 z : BVec Q) = z := by funext i; simp [zPart]
      rw [this]; exact hz
  have h := C.isotropic _ hu _ hv
  have hs : symp (Sum.elim x 0 : BVec Q) (Sum.elim 0 z : BVec Q) = ∑ i, x i * z i := by
    simp [symp, sympForm, Matrix.toBilin'_apply, omegaMat, Fintype.sum_sum_type,
      Matrix.one_apply]
  rw [hs] at h
  rw [dot2, ← h]
  apply Finset.sum_congr rfl
  intro i _
  ring

end P2M_21aab8a6

open P2M_21aab8a6

theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] {k : ℕ} (C : CSSCode Q k)
    (π : Equiv.Perm Q) (D : Q → Op1) (hDu : ∀ i, D i ∈ unitary Op1) (hDd : ∀ i, (D i).IsDiag)
    (hU : PreservesSpace (cssCodespace C) (permOp π * tensorOp D)) :
    PreservesSpace (cssCodespace C) (permOp π) ∧ PreservesSpace (cssCodespace C) (tensorOp D) := by
  classical
  set d : Ket Q → ℂ := fun a => ∏ i, D i (a i) (a i) with hd
  have hd0 : ∀ a, d a ≠ 0 := by
    intro a
    rw [hd]
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => diag_ne_zero (D i) (hDu i) (hDd i) (a i))
  have hUψ : ∀ ψ : Ket Q → ℂ, ∀ a, ((permOp π * tensorOp D) *ᵥ ψ) a = d (a ∘ π) * ψ (a ∘ π) := by
    intro ψ a
    rw [← Matrix.mulVec_mulVec, permOp_mulVec, tensorOp_mulVec D hDd]
  -- coset states
  set cs : Ket Q → (Ket Q → ℂ) := fun u a => if a - u ∈ C.cx then (1 : ℂ) else 0 with hcs
  have hcs_mem : ∀ u, (∀ z ∈ C.cz, dot2 z u = 0) → cs u ∈ cssCodespace C := by
    intro u hu
    rw [mem_css_iff]
    refine ⟨?_, ?_⟩
    · intro a ha z hz
      have hau : a - u ∈ C.cx := by
        by_contra hn
        apply ha
        simp [hcs, hn]
      have : a = u + (a - u) := by abel
      rw [this, dot2_add, hu z hz, css_orth C _ z hau hz, add_zero]
    · intro a x hx
      have : a + x - u = (a - u) + x := by abel
      simp only [hcs, this, Submodule.add_mem_iff_left _ hx]
  have hcs_self : ∀ u, cs u u = 1 := by
    intro u
    simp [hcs]
  have hcomp_zero : (0 : Ket Q) ∘ π = 0 := by
    funext i; simp
  have hcomp_add : ∀ a b : Ket Q, (a + b) ∘ π = a ∘ π + b ∘ π := by
    intro a b; funext i; simp
  -- Fact (a)
  have factA : ∀ a : Ket Q, (∀ z ∈ C.cz, dot2 z (a ∘ π) = 0) → ∀ z ∈ C.cz, dot2 z a = 0 := by
    intro a ha
    have hmem := hU _ (hcs_mem (a ∘ π) ha)
    rw [mem_css_iff] at hmem
    apply hmem.1 a
    rw [hUψ, hcs_self, mul_one]
    exact hd0 _
  -- Fact (b)
  have factB : ∀ x ∈ C.cx, x ∘ π ∈ C.cx := by
    intro x hx
    have h0 : ∀ z ∈ C.cz, dot2 z (0 : Ket Q) = 0 := fun z _ => dot2_zero_right z
    have hmem := hU _ (hcs_mem 0 h0)
    rw [mem_css_iff] at hmem
    have h2 := hmem.2 0 x hx
    rw [hUψ, hUψ, zero_add, hcomp_zero, hcs_self, mul_one] at h2
    by_contra hn
    have : cs 0 (x ∘ π) = 0 := by
      simp [hcs, hn]
    rw [this, mul_zero] at h2
    exact hd0 _ h2.symm
  -- Fact (c)
  have factC : ∀ u : Ket Q, (∀ z ∈ C.cz, dot2 z u = 0) → ∀ x ∈ C.cx, d (u + x ∘ π) = d u := by
    intro u hu x hx
    have hmem := hU _ (hcs_mem u hu)
    rw [mem_css_iff] at hmem
    have h2 := hmem.2 (u ∘ π.symm) x hx
    have hu' : u ∘ ⇑π.symm ∘ ⇑π = u := by
      funext i; simp
    rw [hUψ, hUψ, hcomp_add, Function.comp_assoc, hu', hcs_self, mul_one] at h2
    have : cs u (u + x ∘ π) = 1 := by
      simp only [hcs, add_sub_cancel_left, if_pos (factB x hx)]
    rw [this, mul_one] at h2
    exact h2
  -- Fact (d)
  have factD : ∀ y ∈ C.cx, ∃ x ∈ C.cx, x ∘ π = y := by
    let f : C.cx → C.cx := fun x => ⟨x.1 ∘ π, factB x.1 x.2⟩
    have hf : Function.Injective f := by
      intro x x' hxx
      have h1 : x.1 ∘ π = x'.1 ∘ π := congrArg Subtype.val hxx
      apply Subtype.ext
      funext i
      have := congrFun h1 (π.symm i)
      simpa using this
    have hsurj := Finite.surjective_of_injective hf
    intro y hy
    obtain ⟨x, hx⟩ := hsurj ⟨y, hy⟩
    exact ⟨x.1, x.2, congrArg Subtype.val hx⟩
  refine ⟨?_, ?_⟩
  · intro ψ hψ
    rw [mem_css_iff] at hψ ⊢
    obtain ⟨h1, h2⟩ := hψ
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [permOp_mulVec] at ha
      exact factA a (h1 _ ha)
    · intro a x hx
      rw [permOp_mulVec, permOp_mulVec, hcomp_add]
      exact h2 _ _ (factB x hx)
  · intro ψ hψ
    rw [mem_css_iff] at hψ ⊢
    obtain ⟨h1, h2⟩ := hψ
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [tensorOp_mulVec D hDd] at ha
      apply h1
      intro h0
      apply ha
      rw [h0, mul_zero]
    · intro a x hx
      rw [tensorOp_mulVec D hDd, tensorOp_mulVec D hDd, h2 a x hx]
      by_cases ha : ψ a = 0
      · rw [ha, mul_zero, mul_zero]
      · obtain ⟨x', hx', rfl⟩ := factD x hx
        have := factC a (h1 a ha) x' hx'
        exact congrArg (fun t => t * ψ a) this
