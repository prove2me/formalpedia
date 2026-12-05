-- Prove2me | solution 1 for WeilConjectures.Etale.pushforward_isLocallySurjective_integral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T05:06:29.4171+00:00
-- url     : https://prove2.me/submissions/b72c0834-c0d2-48f6-a553-d30064fe6607

import Mathlib
import Definitions.hex_b7.hex_d8.Def_WeilConjectures_Etale_ClosedComplement
import Definitions.hex_76.hex_31.Def_WeilConjectures_Etale_SheafLocalCriteria
import Theorems.hex_6e.hex_e3.Thm_WeilConjectures_Etale_exists_disjoint_cover_of_isIntegralHom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.pushforward_isLocallySurjective_integral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIntegralHom f]

set_option maxHeartbeats 800000 in

/-- Pushforward along an integral morphism preserves local surjectivity -/
theorem _root_.solution {G G'' : SmallEtaleAbelianSheaf Y} (φ : G ⟶ G'')
    [Sheaf.IsLocallySurjective φ] :
    Sheaf.IsLocallySurjective ((smallEtalePushforward f).map φ) := by
  constructor
  intro U s
  change _ ∈ X.smallGrothendieckTopology (P := @Etale) U
  rw [Scheme.smallGrothendieckTopology_eq_toGrothendieck_smallPretopology (S := X)
    (P := @Etale) (Q := @Etale) le_rfl, Scheme.mem_toGrothendieck_smallPretopology]
  intro u
  have hR := Presheaf.imageSieve_mem (smallEtaleSiteTopology Y) φ.hom
    (U := op ((smallEtaleBaseChange f).obj U)) s
  obtain ⟨V, g, v, hv, n, P, e, hRe, hopen, hcov, hdisj⟩ :=
    exists_disjoint_cover_of_isIntegralHom f U u _ hR
  refine ⟨V, g, v, ?_, inferInstance, hv⟩
  change ∃ t : ToType (G.obj.obj (op ((smallEtaleBaseChange f).obj V))),
    φ.hom.app _ t = G''.obj.map ((smallEtaleBaseChange f).map g).op s
  choose t ht using hRe

  have hcovS : Sieve.ofArrows P e ∈ smallEtaleSiteTopology Y ((smallEtaleBaseChange f).obj V) :=
    (Scheme.ofArrows_mem_smallEtaleTopology_iff e).2 hcov
  have hG := (isSheaf_forget_ab G) _ hcovS
  have hG'' := (isSheaf_forget_ab G'') _ hcovS
  rw [Sieve.ofArrows, ← Presieve.isSheafFor_iff_generate] at hG hG''

  have hcomp : Presieve.Arrows.Compatible (G.obj ⋙ forget AddCommGrpCat) e t := by
    intro i j Z gi gj hij
    by_cases h : i = j
    · subst h
      have : gi = gj := by
        apply MorphismProperty.Over.Hom.ext
        have h1 : gi.left ≫ (e i).left = gj.left ≫ (e i).left := congrArg (fun k ↦ k.left) hij
        exact (cancel_mono (e i).left).1 h1
      rw [this]
    · have : IsEmpty Z.left := by
        refine ⟨fun z ↦ ?_⟩
        have h1 : gi.left ≫ (e i).left = gj.left ≫ (e j).left := congrArg (fun k ↦ k.left) hij
        have h2 : (e i).left (gi.left z) = (e j).left (gj.left z) := by
          rw [← Scheme.Hom.comp_apply, h1, Scheme.Hom.comp_apply]
        exact Set.disjoint_left.1 (hdisj i j h) ⟨_, rfl⟩ ⟨_, h2.symm⟩
      have hz := isZero_obj_of_isEmpty G Z
      have : Subsingleton (ToType (G.obj.obj (op Z))) :=
        (AddCommGrpCat.isZero_iff_subsingleton).1 hz
      exact Subsingleton.elim _ _
  obtain ⟨t₀, ht₀, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hG t hcomp
  refine ⟨t₀, ?_⟩

  refine hG''.isSeparatedFor.ext (fun Z k hk ↦ ?_)
  obtain ⟨i⟩ := hk
  change G''.obj.map (e i).op (φ.hom.app _ t₀) =
    G''.obj.map (e i).op (G''.obj.map ((smallEtaleBaseChange f).map g).op s)
  rw [← ConcreteCategory.comp_apply, ← φ.hom.naturality, ConcreteCategory.comp_apply]
  have := ht₀ i
  change G.obj.map (e i).op t₀ = t i at this
  rw [this, ht i, ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp]

end WeilConjectures.Etale
end

end
