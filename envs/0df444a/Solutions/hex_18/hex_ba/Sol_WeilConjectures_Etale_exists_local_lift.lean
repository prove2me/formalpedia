-- Prove2me | solution 1 for WeilConjectures.Etale.exists_local_lift
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:42:02.880633+00:00
-- url     : https://prove2.me/submissions/81994abb-4cf1-4a08-a036-bb30489ae28a

import Mathlib
import Definitions.hex_81.hex_17.Def_WeilConjectures_Etale_DivisorEpi
import Theorems.hex_6b.hex_89.Thm_WeilConjectures_Curve_exists_local_principal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_local_lift`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {X : Scheme.{0}} [IsIntegral X]

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [SmoothOfRelativeDimension 1 c]

attribute [local instance] WeilConjectures.Etale.ChartData.alg WeilConjectures.Curve.rightAlg

/-- Local surjectivity of the divisor map on a chart -/
theorem _root_.solution (d : ChartData X) (φ' : ToType ((Dq c).obj.obj (op d.obj)))
    (P : Ideal d.B) [hP : P.IsPrime] :
    ∃ (s : d.B) (hs : s ≠ 0), s ∉ P ∧
      ∃ y : ToType ((Gpush X).obj.obj (op (d.away hs).obj)),
        (divMap c).hom.app (op (d.away hs).obj) y = (Dq c).obj.map (d.awayMap hs).op φ' := by
  classical
  let f : (etalePt (kPts c)).obj d.obj → ℤ := Cech.val φ'
  have hcpt : d.obj ∈ @qcObj X := by
    change CompactSpace (Spec d.B)
    infer_instance
  have hfin : (Function.support f).Finite := by
    have := φ'.down.2 d.obj (𝟙 _) hcpt
    convert this using 2
    funext l
    simp [f]
  let T : Finset (HeightOneSpectrum d.B) := hfin.toFinset.image (d.hos (c := c))
  let n : HeightOneSpectrum d.B → ℤ := fun v ↦
    if h : ∃ l ∈ hfin.toFinset, d.hos (c := c) l = v then f h.choose else 0
  have hn : ∀ v ∉ T, n v = 0 := fun v hv ↦ by
    simp only [n]
    rw [dif_neg]
    rintro ⟨l, hl, rfl⟩
    exact hv (Finset.mem_image_of_mem _ hl)
  have hnf : ∀ l, n (d.hos (c := c) l) = f l := fun l ↦ by
    simp only [n]
    split_ifs with h
    · have := h.choose_spec.2
      rw [d.hos_injective this]
    · by_contra hne
      exact h ⟨l, hfin.mem_toFinset.2 (fun h0 ↦ hne h0.symm), rfl⟩
  obtain ⟨s, hsP, x, hx0, hx⟩ := Curve.exists_local_principal (L := d.L) T n hn P
  have hs : s ≠ 0 := fun h ↦ hsP (h ▸ P.zero_mem)
  refine ⟨s, hs, hsP, ?_⟩
  let d' := d.away hs
  have hfx : fieldMap (d.awayMap hs) x ≠ 0 :=
    (map_ne_zero_iff _ (fieldMap (d.awayMap hs)).injective).2 hx0
  let u : Γ(((smallEtaleBaseChange (genericMap X)).obj d'.obj).left, ⊤)ˣ :=
    ((Ne.isUnit hfx).map d'.ψinv).unit
  refine ⟨Gm.mk _ u, ?_⟩
  apply Cech.val_injective
  funext l'
  rw [divMap_val, divMapP_app]
  change d'.ordAt l'.1 (d'.ψ (d'.ψinv (fieldMap (d.awayMap hs) x))) =
    f ((etalePt (kPts c)).map (d.awayMap hs) l')
  rw [ChartData.ψ_ψinv, ordAt_comp]
  erw [d.ordAt_eq _ (d.hos (c := c) ((etalePt (kPts c)).map (d.awayMap hs) l')) rfl]
  rw [hx _ (away_point_not_mem c d hs l'), WithZero.log_exp, neg_neg, hnf]

end WeilConjectures.Etale
end

end
