-- Prove2me | Definitions.hex_de.hex_24.Def_WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy1
-- name    : WeilConjectures_TraceFormula_FinitenessCoverIsomHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:12:32.412267+00:00
-- url     : https://prove2.me/theorems/de242c6a-e078-56dc-9dfb-2d01ff65dec3
-- title:
--   Trivializations give frames, and the framed locus is closed
-- statement:
--   A trivialization of $w^*L$ for an étale $w$ gives a frame over $w$ (`exists_frame_of_pullbackIso`); for $L$ finite locally constant, `Xg L M₀` is also closed (`isClosed_Xg`).
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.4 (tag 03RV), p. 101 (a sheaf is finite locally constant if and only if it is represented by a finite étale scheme). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_b1.hex_75.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frame_of_iso
import Definitions.hex_7c.hex_ca.Def_WeilConjectures_TraceFormula_FinitenessCoverIsom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Trivializations give frames, and the framed locus is closed -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.Etale.Torsor WeilConjectures.Etale.LocConstU

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {X : Scheme.{u}} {L : SmallEtaleAbelianSheaf X}

lemma exists_frame_of_pullbackIso {M₀ : Type u} [AddCommGroup M₀] {M : Ab.{u + 1}}
    (eM : M ≅ abOf M₀) {W : Scheme.{u}} (w : W ⟶ X) [AlgebraicGeometry.Etale w]
    (ψ : (smallEtalePullback w).obj L ≅ cst W M) :
    ∃ f : M₀ →+ Γs L (Scheme.Etale.mk w), IsFrame f :=
  WeilConjectures.TraceFormula.Finiteness.exists_frame_of_iso (Scheme.Etale.mk w)
    ((restrIsoPullback w).app L ≪≫ ψ ≪≫ (constantSheaf _ _).mapIso eM ≪≫ constIsoLC _)

lemma isClosed_Xg (hL : IsFiniteLocallyConstant L) (M₀ : Type u) [AddCommGroup M₀] [Finite M₀] :
    IsClosed (Xg L M₀) := by
  obtain ⟨Pr⟩ := hL
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨j, x₀, hx₀⟩ := Pr.cover.exists_eq x
  have hj : AlgebraicGeometry.Etale (Pr.cover.f j) := Pr.cover.map_prop j
  have : Finite (ToType (Pr.coefficient j)) := Pr.coefficient_finite j
  obtain ⟨N₀, _, _, ⟨eN⟩⟩ := exists_small_model (Pr.coefficient j)
  obtain ⟨g, hg⟩ := exists_frame_of_pullbackIso (L := L) eN (Pr.cover.f j) (Pr.pullbackIso j)
  let Uj := Scheme.Etale.mk (Pr.cover.f j)
  have hUj : AlgebraicGeometry.Etale Uj.hom := Uj.prop
  refine ⟨Set.range Uj.hom, ?_, Uj.hom.isOpenMap.isOpen_range, ⟨x₀, hx₀⟩⟩
  rintro y ⟨u, rfl⟩ ⟨W, f, hf, w, hw⟩
  apply hx
  obtain ⟨z, -, -⟩ := LocConstU.exists_pt_pullback (toTop W) (toTop Uj) w u hw
  obtain ⟨e⟩ := nonempty_addEquiv_of_frames z (hf.restrict (pullback.fst (toTop W) (toTop Uj)))
    (hg.restrict (pullback.snd (toTop W) (toTop Uj)))
  exact ⟨Uj, g.comp e.toAddMonoidHom, hg.comp_addEquiv e, x₀, hx₀⟩

end WeilConjectures.TraceFormula.Finiteness


