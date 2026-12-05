-- Prove2me | solution 1 for WeilConjectures.P1Proper.exists_ringEquiv_quotient_of_isPushout
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-28T17:43:03.146382+00:00
-- url     : https://prove2.me/submissions/23e8ef86-4068-449b-9d29-69bc811bc92d

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.exists_ringEquiv_quotient_of_isPushout`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false

universe u

section Pushout

/-- A pushout along a surjection of commutative rings is a quotient by the extended kernel -/
theorem _root_.solution {A B T P : CommRingCat.{u}} {a : A ⟶ B}
    {t : A ⟶ T} {b : B ⟶ P} {tb : T ⟶ P} (h : IsPushout a t b tb)
    (ht : Function.Surjective t.hom) :
    ∃ e : (B ⧸ (RingHom.ker t.hom).map a.hom) ≃+* P,
      ∀ x : B, e (Ideal.Quotient.mk _ x) = b x := by
  set K := (RingHom.ker t.hom).map a.hom
  let eT := RingHom.quotientKerEquivOfSurjective ht
  let τ : T →+* B ⧸ K :=
    (Ideal.quotientMap K a.hom Ideal.le_comap_map).comp eT.symm.toRingHom
  have hτ : ∀ x : A, τ (t x) = Ideal.Quotient.mk K (a x) := by
    intro x
    have : eT.symm (t x) = Ideal.Quotient.mk _ x := by
      rw [RingEquiv.symm_apply_eq]; rfl
    simp only [τ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, this,
      Ideal.quotientMap_mk]
  let π : B ⟶ CommRingCat.of (B ⧸ K) := CommRingCat.ofHom (Ideal.Quotient.mk K)
  have hw : a ≫ π = t ≫ CommRingCat.ofHom τ := by
    ext x; exact (hτ x).symm
  let d : P ⟶ CommRingCat.of (B ⧸ K) := h.desc π (CommRingCat.ofHom τ) hw
  have hK : K ≤ RingHom.ker b.hom := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker]
    have := congrArg (fun φ => φ.hom x) h.w
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at this
    rw [this, (RingHom.mem_ker).mp hx, map_zero]
  let ι : B ⧸ K →+* P := Ideal.Quotient.lift K b.hom hK
  have h1 : ∀ x, d.hom (ι x) = x := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    change (b ≫ d).hom x = _
    rw [h.inl_desc]
    rfl
  have h3 : d ≫ CommRingCat.ofHom ι = 𝟙 P := by
    apply h.hom_ext
    · rw [← Category.assoc, h.inl_desc]
      ext x; simp [π, ι]
    · rw [← Category.assoc, h.inr_desc]
      ext y
      obtain ⟨x, rfl⟩ := ht y
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
        CommRingCat.hom_id, RingHom.id_apply]
      rw [hτ x, Ideal.Quotient.lift_mk]
      have := congrArg (fun φ => φ.hom x) h.w
      simpa using this
  refine ⟨RingEquiv.ofRingHom ι d.hom ?_ ?_, fun x => rfl⟩
  · have := congrArg CommRingCat.Hom.hom h3
    simpa using this
  · ext x; exact h1 x

end Pushout

end WeilConjectures.P1Proper
end

end
