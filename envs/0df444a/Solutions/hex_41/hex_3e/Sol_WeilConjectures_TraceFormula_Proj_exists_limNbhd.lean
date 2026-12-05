-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Proj.exists_limNbhd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:29:29.57235+00:00
-- url     : https://prove2.me/submissions/f4a76c99-2ed7-44d2-bd82-90a24167747f

import Mathlib
import Definitions.hex_8c.hex_d5.Def_WeilConjectures_TraceFormula_ProjOShLimit
import Theorems.hex_58.hex_5d.Thm_WeilConjectures_Etale_ProLim_exists_desc_local

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Proj.exists_limNbhd`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

section BcN

variable {X X' : Scheme.{u}} (g : X' ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ X')

end BcN

variable {Y : Scheme.{u}}
  {I : Type u}
  [SmallCategory I]
  [IsCofiltered I]
  {E : I ⥤ Y.Etale}
  [∀ i, IsAffine (E.obj i).left]
  {c : Cone (Ed E)}
  (hc : IsLimit c)
  {Ω : Type u}
  [Field Ω]
  [IsSepClosed Ω]
  (s' : Spec (.of Ω) ⟶ c.pt)

include hc in

/-- Étale neighbourhoods of a limit come from a stage -/
theorem _root_.solution (N : Nbhd s') :
    ∃ (l : I) (W : (E.obj l).left.Etale) (_ : IsAffine W.left)
      (lz : Spec (.of Ω) ⟶ (limObj (c := c) l W).left)
      (hlz : lz ≫ (limObj (c := c) l W).hom = s'),
      Nonempty (mkN (limObj (c := c) l W) lz hlz ⟶ N) := by
  have hU : Etale N.1.hom := N.1.prop
  have : ∀ i, IsAffine ((Ed E).obj i) := fun i ↦ inferInstanceAs (IsAffine (E.obj i).left)
  let l₀ : Spec (.of Ω) ⟶ N.1.left := N.2.left
  obtain ⟨l, V, hV, g, hg, h, hh, z, hz⟩ :=
    exists_desc_local (D := Ed E) hc N.1.hom (l₀ default)
  let W : (E.obj l).left.Etale := Scheme.Etale.mk g
  have hsnd : Etale (pullback.snd g (c.π.app l)) :=
    MorphismProperty.pullback_snd (P := @Etale) _ _ hg
  have hhe : Etale h := by
    have : Etale (h ≫ N.1.hom) := by rw [hh]; exact hsnd
    exact MorphismProperty.of_postcomp (W := @Etale) (W' := @Etale) h N.1.hom hU this
  obtain ⟨lz, hlz, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed h N.2.left z hz
  have hlz' : lz ≫ (limObj (c := c) l W).hom = s' := by
    change lz ≫ pullback.snd g (c.π.app l) = s'
    rw [← hh, ← Category.assoc, hlz]
    exact Over.w N.2
  exact ⟨l, W, hV, lz, hlz', ⟨mkNHom (MorphismProperty.Over.homMk h hh trivial) hlz⟩⟩

variable (l : I) (W : (E.obj l).left.Etale) [IsAffine W.left]
  (lz : Spec (.of Ω) ⟶ (limObj (c := c) l W).left) (hlz : lz ≫ (limObj (c := c) l W).hom = s')

end WeilConjectures.TraceFormula.Proj
end

end
