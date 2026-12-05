-- Prove2me | Definitions.hex_de.hex_e6.Def_WeilConjectures_Etale_SmallGeneratorsHeavy
-- name    : WeilConjectures_Etale_SmallGeneratorsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:20:23.10543+00:00
-- url     : https://prove2.me/theorems/dee65eb5-37d3-5102-a7da-c266a517e341
-- title:
--   Finitely many small generating sections suffice at a point
-- statement:
--   For a locally noetherian scheme $X$, a constructible torsion sheaf $G$ and a point $x$, there is a finite set $S$ of generating sections, each over an affine étale object mapping into an affine open of $X$, such that the induced map $\bigoplus_{a\in S}j_{a!}\mathbb Z/N_a\to G$ is surjective on stalks at every geometric point over $x$ (`exists_finset_epi_stk_small`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.2 (tag 03SA): on a quasi-compact quasi-separated scheme a torsion abelian sheaf is a filtered colimit of constructible abelian sheaves, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_07.Def_WeilConjectures_Etale_StalkInjectivitySpreadHeavy1
import Definitions.hex_0a.hex_bf.Def_WeilConjectures_Etale_TorsionPresentationDiagramHeavy
import Definitions.hex_1f.hex_d3.Def_WeilConjectures_Etale_SmallGenerators

attribute [local instance] WeilConjectures.Etale.EmbedGlobal.hasFiniteBiproducts_sheafGG

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finitely many small generating sections suffice at a point -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
open scoped ZeroObject

namespace WeilConjectures.Etale.EmbedGlobal

open WeilConjectures.Etale.Embed (stk stk_map_germ epi_stk_map_iff exists_stalk_addEquiv)

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

variable {X : Scheme.{u}}

theorem exists_finset_epi_stk_small [IsLocallyNoetherian X] {G : SmallEtaleAbelianSheaf X}
    (hG : IsConstructibleTorsion G) (x : X) :
    ∃ S : Finset (Gen G), (∀ a ∈ S, IsSmallEt a.V) ∧ ∀ (Ω : Type u) [Field Ω] [IsSepClosed Ω]
      (s : Spec (.of Ω) ⟶ X), s default = x → Epi ((stk s).map (genTot S)) := by
  classical
  let s₀ := geomPt X x
  obtain ⟨E, hE, hEq⟩ := exists_stalk_addEquiv hG x
  obtain ⟨e₀⟩ := hEq _ s₀ (geomPt_default X x)
  have hfin : Finite (ToType ((stk s₀).obj G)) := Finite.of_equiv _ e₀.symm.toEquiv
  have := Fintype.ofFinite (ToType ((stk s₀).obj G))
  have hgen : ∀ z : ToType ((stk s₀).obj G), ∃ (a : Gen G)
      (v : (Scheme.pointSmallEtale s₀).fiber.obj a.V), IsSmallEt a.V ∧
      (Scheme.pointSmallEtale s₀).toPresheafFiber a.V v G.obj a.s = z := fun z ↦
    exists_gen_germ_small s₀ z (addOrderOf_pos z) (addOrderOf_nsmul_eq_zero z)
  choose a v has hav using hgen
  let S : Finset (Gen G) := Finset.univ.image a
  have hSs : ∀ b ∈ S, IsSmallEt b.V := by
    intro b hb
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hb
    exact has z
  have hsurj : Epi ((stk s₀).map (genTot S)) := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro z
    have hz : a z ∈ S := Finset.mem_image_of_mem _ (Finset.mem_univ z)
    refine ⟨(stk s₀).map (biproduct.ι (fun b : S ↦ b.1.sheaf) ⟨a z, hz⟩)
      ((Scheme.pointSmallEtale s₀).toPresheafFiber (a z).V (v z) (genSheaf (a z).V (a z).N).obj
        (eSec (a z).V (a z).N)), ?_⟩
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ι_genTot]
    erw [stk_map_germ, gen_app_eSec]
    exact hav z
  have hQ : IsConstructibleTorsion (cokernel (genTot S)) :=
    isConstructibleTorsion_cokernel (genTot S) (isConstructibleTorsion_C S) hG
  obtain ⟨EQ, -, hEQ⟩ := exists_stalk_addEquiv hQ x
  obtain ⟨eQ⟩ := hEQ _ s₀ (geomPt_default X x)
  have hz₀ : IsZero ((stk s₀).obj (cokernel (genTot S))) := (epi_stk_map_iff s₀ _).1 hsurj
  have hsub : Subsingleton (ToType EQ) := by
    have : Subsingleton (ToType ((stk s₀).obj (cokernel (genTot S)))) :=
      (AddCommGrpCat.isZero_iff_subsingleton).1 hz₀
    exact eQ.symm.toEquiv.subsingleton
  refine ⟨S, hSs, fun Ω _ _ s hs ↦ ?_⟩
  obtain ⟨e⟩ := hEQ Ω s hs
  rw [epi_stk_map_iff]
  exact (AddCommGrpCat.isZero_iff_subsingleton).2 e.toEquiv.subsingleton

end WeilConjectures.Etale.EmbedGlobal


