-- Prove2me | Definitions.hex_91.hex_fe.Def_WeilConjectures_Etale_ProLimitDescendedRefinementHeavy
-- name    : WeilConjectures_Etale_ProLimitDescendedRefinementHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T22:48:47.766281+00:00
-- url     : https://prove2.me/theorems/91fe8600-8710-5e9d-b4e7-8ff48288d67b
-- title:
--   Étale objects and coverings over a descended affine object descend to a stage
-- statement:
--   In the limit setting with affine transition maps: for an affine étale $E_i$-object $V$, every étale $U\to V_\infty$ and point of $U$ is dominated near that point by a descended affine object (`exists_desc_of_isAffine`), and every covering sieve of $V_\infty$ contains, near each point, a descended morphism from an affine object (`exists_desc_mem_of_isAffine`).
--
--   This is a heavy companion: it holds these statements, which the module's light part leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_58.hex_5d.Thm_WeilConjectures_Etale_ProLim_exists_desc_local
import Definitions.hex_8c.hex_b0.Def_WeilConjectures_Etale_ProLimitDescendedRefinement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Étale objects and coverings over a descended affine object descend to a stage -/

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

variable {V' : (E.obj l.left).left.Etale} (g : V'.left ⟶ (stageD i V).obj l)
  (hg : V'.hom = g ≫ pullback.snd V.hom ((Ed E).map l.hom))

end Square

section Local

variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]

include hc in

theorem exists_desc_of_isAffine (i : I) (V : (E.obj i).left.Etale) [IsAffine V.left]
    {U : Scheme.{u}} (f : U ⟶ (limObj (c := c) i V).left) [Etale f] (u : U) :
    ∃ (l : Over i) (V' : (E.obj l.left).left.Etale) (_ : IsAffine V'.left)
      (d : DescHom l.hom V' V) (h : (limObj (c := c) l.left V').left ⟶ U),
      h ≫ f = (descLim (c := c) d).left ∧ f u ∈ Set.range (descLim (c := c) d).left := by
  obtain ⟨l, V'', hV'', g, hg, h, hh, ⟨z, rfl⟩⟩ :=
    exists_desc_local (D := stageD i V) (isLimitStage hc i V) f u
  let d := descOfStage i V l (V' := stageEtale i V l g) g rfl
  let e := (isPullback_descOfStage (c := c) i V l (V' := stageEtale i V l g) g rfl).isoPullback
  refine ⟨l, stageEtale i V l g, hV'', d, e.hom ≫ h, ?_, ⟨e.inv z, ?_⟩⟩
  · rw [Category.assoc, hh]
    exact IsPullback.isoPullback_hom_snd _
  · rw [← Scheme.Hom.comp_apply, hh]
    have : (descLim (c := c) d).left = e.hom ≫ pullback.snd _ _ :=
      (IsPullback.isoPullback_hom_snd _).symm
    refine (congrArg (fun φ ↦ φ (e.inv z)) this).trans ?_
    have hz : e.hom (e.inv z) = z := by simp
    exact congrArg (fun x ↦ (pullback.snd g ((stageCone (c := c) i V).π.app l)) x) hz

include hc in

theorem exists_desc_mem_of_isAffine (i : I) (V : (E.obj i).left.Etale) [IsAffine V.left]
    {S : Sieve (limObj (c := c) i V)}
    (hS : S ∈ Scheme.smallEtaleTopology c.pt (limObj (c := c) i V))
    (x : (limObj (c := c) i V).left) :
    ∃ (l : Over i) (V' : (E.obj l.left).left.Etale) (_ : IsAffine V'.left)
      (d : DescHom l.hom V' V), S.arrows (descLim (c := c) d) ∧
        x ∈ Set.range (descLim (c := c) d).left := by
  obtain ⟨𝒰, h𝒰, hP, hle⟩ := (Scheme.mem_smallGrothendieckTopology _ _).1 hS
  obtain ⟨j, y, rfl⟩ := 𝒰.exists_eq x
  have : Etale (𝒰.f j) := 𝒰.map_prop j
  obtain ⟨l, V', hV', d, h, hh, hx⟩ := exists_desc_of_isAffine hc i V (𝒰.f j) y
  refine ⟨l, V', hV', d, ?_, hx⟩
  have hmem := hle _ _ (Presieve.ofArrows.mk j)
  have hw : h ≫ (𝒰.X j ↘ c.pt) = (limObj (c := c) l.left V').hom := by
    rw [← comp_over (𝒰.f j) c.pt, ← Category.assoc, hh]
    exact descLim_left_snd d
  have e : descLim (c := c) d =
      MorphismProperty.Over.homMk (A := limObj (c := c) l.left V')
        (B := (𝒰.X j).asOverProp c.pt (hP j)) h (by exact hw) trivial ≫
        (𝒰.f j).asOverProp c.pt := by
    apply MorphismProperty.Over.Hom.ext
    exact hh.symm
  rw [e]
  exact S.downward_closed hmem _

section OpenPiece

variable (i : I) (V : (E.obj i).left.Etale) {R : CommRingCat.{u}} (ι : Spec R ⟶ V.left)
  [IsOpenImmersion ι]

end OpenPiece

variable [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]

end Local

end WeilConjectures.Etale.ProLim


