-- Prove2me | solution 1 for NonAbelianSidonDichotomy.dic_psidon_extension_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T08:19:25.256533+00:00
-- url     : https://prove2.me/submissions/2690aed0-640b-4c09-8398-62d516000324

import Mathlib
import Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3

open NonAbelianSidonDichotomy

theorem solution {H : Type} [DecidableEq H] (Hops : AbGroupOps H) (z : H)
    (hz2 : Hops.mul z z = Hops.one) (U : H → Prop) (v : H) :
    IsPSidon (dicGenOps Hops z hz2) (fun p => (p.2 = false ∧ U p.1) ∨ p = (v, true)) ↔
      (IsPSidon Hops.toGroupOps U ∧
       (∀ u1 u2 : H, U u1 → U u2 → Hops.mul u1 u2 ≠ z) ∧
       (∀ u1 u2 : H, U u1 → U u2 → u1 ≠ u2 → Hops.mul u1 u2 ≠ Hops.one)) := by
  let inst : CommGroup H :=
    { mul := Hops.mul, one := Hops.one, inv := Hops.inv
      mul_assoc := Hops.mul_assoc, one_mul := Hops.one_mul, mul_one := Hops.mul_one
      inv_mul_cancel := Hops.inv_mul, mul_comm := Hops.mul_comm }
  have em : ∀ x y : H, Hops.mul x y = x * y := fun _ _ => rfl
  have ei : ∀ x : H, Hops.inv x = x⁻¹ := fun _ => rfl
  have e1 : Hops.one = (1 : H) := rfl
  have hzz : z * z = 1 := hz2
  have hzi : z⁻¹ = z := by rw [inv_eq_iff_mul_eq_one]; exact hzz
  show _ ↔ (∀ a b c d : H, U a → U b → U c → U d → a * b = c * d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
       (∀ u1 u2 : H, U u1 → U u2 → u1 * u2 ≠ z) ∧
       (∀ u1 u2 : H, U u1 → U u2 → u1 ≠ u2 → u1 * u2 ≠ 1)
  constructor
  · intro hP
    refine ⟨?_, ?_, ?_⟩
    · intro a b c d ha hb hc hd hab
      have := hP (a, false) (b, false) (c, false) (d, false) (Or.inl ⟨rfl, ha⟩) (Or.inl ⟨rfl, hb⟩)
        (Or.inl ⟨rfl, hc⟩) (Or.inl ⟨rfl, hd⟩) (by simp [dicGenOps, em, hab])
      simpa using this
    · intro u1 u2 h1 h2 h
      have := hP (u1, false) (u2, false) (v, true) (v, true) (Or.inl ⟨rfl, h1⟩) (Or.inl ⟨rfl, h2⟩)
        (Or.inr rfl) (Or.inr rfl) (by simp [dicGenOps, em, ei, h, hzi])
      simp at this
    · intro u1 u2 h1 h2 hne h
      have hu : u2⁻¹ = u1 := by rw [inv_eq_iff_mul_eq_one, mul_comm]; exact h
      have := hP (u1, false) (v, true) (v, true) (u2, false) (Or.inl ⟨rfl, h1⟩) (Or.inr rfl)
        (Or.inr rfl) (Or.inl ⟨rfl, h2⟩) (by simp [dicGenOps, em, ei, hu]; exact mul_comm _ _)
      simp at this
      exact hne this
  · rintro ⟨hP, h2, h3⟩
    rintro ⟨a, ba⟩ ⟨b, bb⟩ ⟨c, bc⟩ ⟨d, bd⟩ ha hb hc hd hh
    cases ba <;> cases bb <;> cases bc <;> cases bd <;>
      simp [dicGenOps, em, ei, e1, hzi] at ha hb hc hd hh ⊢
    · exact hP a b c d ha hb hc hd hh
    · have hc' := hc.symm; subst hc'; have hd' := hd.symm; subst hd'
      exact (h2 a b ha hb (by simpa using hh)).elim
    · have hb' := hb.symm; subst hb'; have hd' := hd.symm; subst hd'
      exact ⟨mul_right_cancel hh, rfl⟩
    · have hb' := hb.symm; subst hb'; have hc' := hc.symm; subst hc'
      by_cases hne : a = d
      · exact ⟨hne, rfl⟩
      · have : a = d⁻¹ := by
          apply mul_right_cancel (b := v)
          rw [hh]; exact mul_comm _ _
        exact (h3 a d ha hd hne (by rw [this]; exact inv_mul_cancel d)).elim
    · have ha' := ha.symm; subst ha'; have hd' := hd.symm; subst hd'
      by_cases hne : b = c
      · exact ⟨rfl, hne⟩
      · have : b⁻¹ = c := mul_left_cancel (a := v) (by rw [hh]; exact mul_comm _ _)
        exact (h3 b c hb hc hne (by rw [← this]; exact mul_inv_cancel b)).elim
    · have ha' := ha.symm; subst ha'; have hc' := hc.symm; subst hc'
      exact ⟨rfl, inv_injective (mul_left_cancel hh)⟩
    · have ha' := ha.symm; subst ha'; have hb' := hb.symm; subst hb'
      exact (h2 c d hc hd (by simpa using hh.symm)).elim
    · have ha' := ha.symm; subst ha'; have hb' := hb.symm; subst hb'; have hc' := hc.symm; subst hc'; have hd' := hd.symm; subst hd'
      exact Or.inl ⟨rfl, rfl⟩
