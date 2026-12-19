-- Prove2me | solution 1 for InverseGalois.fundamentalGroup_punctured_plane_one
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T14:56:36.854772+00:00
-- url     : https://prove2.me/submissions/63d56886-9c41-49cb-9c9d-7dd8ef97c01c

import Mathlib
set_option autoImplicit false
open scoped ContinuousMap
namespace PP

abbrev X (a : ℂ) := {z : ℂ // z ∉ ({a} : Set ℂ)}

lemma ne_a {a : ℂ} (z : X a) : z.1 - a ≠ 0 := by
  intro h
  exact z.2 (by simpa [sub_eq_zero] using h)

noncomputable def rmap (a : ℂ) : C(X a, Circle) where
  toFun z := ⟨(z.1 - a) / ((‖z.1 - a‖ : ℝ) : ℂ), by
    have := norm_ne_zero_iff.2 (ne_a z)
    simp [Submonoid.unitSphere, norm_div, this]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine Continuous.div (by fun_prop) (by fun_prop) ?_
    intro z
    exact_mod_cast norm_ne_zero_iff.2 (ne_a z)

def imap (a : ℂ) : C(Circle, X a) where
  toFun w := ⟨a + (w : ℂ), by
    have := w.2
    simp only [Set.mem_singleton_iff]
    intro h
    have h2 : (w : ℂ) = 0 := by linear_combination h
    have := Circle.norm_coe w
    simp [h2] at this⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    fun_prop


lemma coef_pos {a : ℂ} (z : X a) (t : unitInterval) :
    0 < (1 - (t : ℝ)) + (t : ℝ) / ‖z.1 - a‖ := by
  have hn : 0 < ‖z.1 - a‖ := norm_pos_iff.2 (ne_a z)
  have h0 := t.2.1
  have h1 := t.2.2
  by_cases ht : (t : ℝ) = 0
  · simp [ht]
  · have : 0 < (t : ℝ) := lt_of_le_of_ne h0 (Ne.symm ht)
    have : 0 < (t : ℝ) / ‖z.1 - a‖ := by positivity
    linarith

noncomputable def hom (a : ℂ) : (ContinuousMap.id (X a)).Homotopy ((imap a).comp (rmap a)) where
  toFun p := ⟨a + (((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖p.2.1 - a‖ : ℝ) : ℂ) * (p.2.1 - a), by
    simp only [Set.mem_singleton_iff]
    intro h
    have h2 : ((((1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖p.2.1 - a‖ : ℝ) : ℂ) * (p.2.1 - a)) = 0 := by
      linear_combination h
    rcases mul_eq_zero.1 h2 with h3 | h3
    · have := coef_pos p.2 p.1
      have h4 : (1 - (p.1 : ℝ)) + (p.1 : ℝ) / ‖p.2.1 - a‖ = 0 := by exact_mod_cast h3
      linarith
    · exact ne_a p.2 h3⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    have hc : Continuous fun p : unitInterval × X a => ‖(p.2.1 : ℂ) - a‖ := by fun_prop
    refine Continuous.add continuous_const (Continuous.mul ?_ (by fun_prop))
    refine Complex.continuous_ofReal.comp ?_
    refine Continuous.add (by fun_prop) (Continuous.div (by fun_prop) hc ?_)
    intro p
    exact norm_ne_zero_iff.2 (ne_a p.2)
  map_zero_left z := by
    ext
    simp
  map_one_left z := by
    ext
    have hn : ‖z.1 - a‖ ≠ 0 := norm_ne_zero_iff.2 (ne_a z)
    have hn' : ((‖z.1 - a‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
    show a + (((1 - (1:ℝ)) + (1:ℝ) / ‖z.1 - a‖ : ℝ) : ℂ) * (z.1 - a) =
      a + (z.1 - a) / ((‖z.1 - a‖ : ℝ) : ℂ)
    push_cast
    field_simp
    ring

noncomputable def hequiv (a : ℂ) : X a ≃ₕ Circle where
  toFun := rmap a
  invFun := imap a
  left_inv := ⟨(hom a).symm⟩
  right_inv := by
    have : (rmap a).comp (imap a) = ContinuousMap.id Circle := by
      ext w
      have hw := Circle.norm_coe w
      show ((a + (w:ℂ)) - a) / ((‖(a + (w:ℂ)) - a‖ : ℝ) : ℂ) = w
      simp [hw]
    rw [this]

theorem pi1_equiv_of_hequiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (h : X ≃ₕ Y) (x : X) :
    Nonempty (FundamentalGroup X x ≃* FundamentalGroup Y (h.toFun x)) := by
  let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv h
  refine ⟨MulEquiv.ofBijective (FundamentalGroup.map h.toFun x) ⟨?_, ?_⟩⟩
  · intro a b hab
    exact E.functor.map_injective hab
  · intro b
    exact E.functor.map_surjective b

theorem pi1_circle (y : Circle) :
    Nonempty (FundamentalGroup Circle y ≃* Multiplicative ℤ) := by
  have hp := Circle.isAddQuotientCoveringMap_exp
  let e : (Circle.exp ⁻¹' {(1:Circle)}) := ⟨0, by simp⟩
  have hpc : PathConnectedSpace Circle := by
    rw [pathConnectedSpace_iff_univ, ← Circle.exp_surjective.range_eq]
    exact isPathConnected_range Circle.exp.continuous
  let A := hp.fundamentalGroupEquiv e
  let f : ℤ →+ AddSubgroup.zmultiples (2 * Real.pi) :=
    AddMonoidHom.codRestrict (zmultiplesHom ℝ (2 * Real.pi)) _
      (fun n => by simp [zmultiplesHom_apply, AddSubgroup.mem_zmultiples_iff])
  have hf : Function.Bijective f := by
    constructor
    · intro a b hab
      have := congrArg Subtype.val hab
      simp [f, zmultiplesHom_apply] at this
      exact_mod_cast this
    · rintro ⟨x, hx⟩
      obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1 hx
      exact ⟨n, Subtype.ext (by simpa [f, zmultiplesHom_apply] using hn)⟩
  let B : Multiplicative ℤ ≃* Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    AddEquiv.toMultiplicative (AddEquiv.ofBijective f hf)
  let C : (Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)))ᵐᵒᵖ ≃*
      Multiplicative (AddSubgroup.zmultiples (2 * Real.pi)) :=
    { toFun := MulOpposite.unop
      invFun := MulOpposite.op
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun a b => by simp [mul_comm] }
  exact ⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected y 1).trans
    ((A.trans C).trans B.symm)⟩



theorem main (a x : ℂ) (hx : x ∉ ({a} : Set ℂ)) :
    Nonempty (FundamentalGroup {z : ℂ // z ∉ ({a} : Set ℂ)} ⟨x, hx⟩ ≃* Multiplicative ℤ) := by
  obtain ⟨e1⟩ := pi1_equiv_of_hequiv (hequiv a) (⟨x, hx⟩ : X a)
  obtain ⟨e2⟩ := pi1_circle ((hequiv a).toFun ⟨x, hx⟩)
  exact ⟨e1.trans e2⟩

end PP

theorem solution (a x : ℂ) (hx : x ∉ ({a} : Set ℂ)) :
    Nonempty (FundamentalGroup {z : ℂ // z ∉ ({a} : Set ℂ)} ⟨x, hx⟩ ≃* Multiplicative ℤ) :=
  PP.main a x hx
