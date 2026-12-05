-- Prove2me | solution 1 for WeilConjectures.Etale.ProLim.exists_desc_refinement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:55:08.311942+00:00
-- url     : https://prove2.me/submissions/e127c80a-6cdc-478c-90ca-fcdeff6c5240

import Mathlib
import Definitions.hex_91.hex_fe.Def_WeilConjectures_Etale_ProLimitDescendedRefinementHeavy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.ProLim.exists_desc_refinement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.Etale.ProLim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c)

section Square

variable (i : I) (V : (E.obj i).left.Etale) (l : Over i)

variable {V' : (E.obj l.left).left.Etale}

end Square

section Local

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]

section OpenPiece

variable (i : I) (V : (E.obj i).left.Etale) {R : CommRingCat.{u}} (ι : Spec R ⟶ V.left)
  [IsOpenImmersion ι]

end OpenPiece

variable [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

include hc in

/-- Covering sieves over a descended object are refined by finitely many descended morphisms -/
theorem _root_.solution (i : I) (V : (E.obj i).left.Etale) [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] {S : Sieve (limObj (c := c) i V)}
    (hS : S ∈ Scheme.smallEtaleTopology c.pt (limObj (c := c) i V)) :
    ∃ (ι : Type u) (_ : Finite ι) (k : ι → I) (a : ∀ α, k α ⟶ i)
      (V' : ∀ α, (E.obj (k α)).left.Etale) (_ : ∀ α, IsAffine (V' α).left)
      (d : ∀ α, DescHom (a α) (V' α) V), (∀ α, S.arrows (descLim (c := c) (d α))) ∧
        ∀ x, ∃ α, x ∈ Set.range (descLim (c := c) (d α)).left := by
  have pt : ∀ x : (limObj (c := c) i V).left, ∃ (k : I) (a : k ⟶ i)
      (V' : (E.obj k).left.Etale) (_ : IsAffine V'.left) (d : DescHom a V' V),
      S.arrows (descLim (c := c) d) ∧ x ∈ Set.range (descLim (c := c) d).left := by
    intro x
    obtain ⟨R, ι, hι, ⟨r, hr⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
      (U := ⊤) (x := pullback.fst V.hom (c.π.app i) x) trivial
    obtain ⟨x', -, hx'⟩ := exists_preimage_of_isPullback (isPullback_openPiece (c := c) i V ι) r x hr
    have hS' : S.pullback (descLim (c := c) (openPieceHom i V ι)) ∈
        Scheme.smallEtaleTopology c.pt _ :=
      GrothendieckTopology.pullback_stable _ _ hS
    have : IsAffine (openPiece i V ι).left := inferInstanceAs (IsAffine (Spec R))
    obtain ⟨l, V', hV', d', hd'S, ⟨y, hy⟩⟩ :=
      exists_desc_mem_of_isAffine hc i (openPiece i V ι) hS' x'
    refine ⟨l.left, l.hom ≫ 𝟙 i, V', hV', (openPieceHom i V ι).comp d', ?_, ⟨y, ?_⟩⟩
    · rw [descLim_comp]
      exact hd'S
    · rw [descLim_comp_left, Scheme.Hom.comp_apply, hy]
      exact hx'
  choose k a V' hV' d hdS hx using pt
  have : CompactSpace (limObj (c := c) i V).left :=
    Scheme.compactSpace_of_isLimit _ _ (isLimitStage hc i V)
  have hopen : ∀ x, IsOpen (Set.range (descLim (c := c) (d x)).left) := fun x ↦ by
    have := etale_left (descLim (c := c) (d x))
    exact (descLim (c := c) (d x)).left.isOpenMap.isOpen_range
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ hopen
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, hx x⟩)
  refine ⟨t, inferInstance, fun α ↦ k α, fun α ↦ a α, fun α ↦ V' α, fun α ↦ hV' α,
    fun α ↦ d α, fun α ↦ hdS α, fun y ↦ ?_⟩
  obtain ⟨α, hα, hy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ y))
  exact ⟨⟨α, hα⟩, hy⟩

end Local

end WeilConjectures.Etale.ProLim
end

end
