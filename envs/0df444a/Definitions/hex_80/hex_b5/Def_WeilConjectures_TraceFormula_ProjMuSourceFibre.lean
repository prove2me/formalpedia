-- Prove2me | Definitions.hex_80.hex_b5.Def_WeilConjectures_TraceFormula_ProjMuSourceFibre
-- name    : WeilConjectures_TraceFormula_ProjMuSourceFibre
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:39:54.018863+00:00
-- url     : https://prove2.me/theorems/80b5887f-24d1-5d4f-b5d2-433bbe3af171
-- title:
--   The multiplication map of projective spaces
-- statement:
--   `P1W W` is the projective line over a scheme $W$; for a ring $O$: `eSP` identifies $\mathbb P^N_O\times\mathbb P^1$ with the projective line over $\mathbb P^N_O$, `Zμ` is the base change of the multiplication map $\mu$ along $O\to O'$, and a local ring with infinite residue field has $n$ elements with invertible pairwise differences.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_31.hex_be.Def_WeilConjectures_TraceFormula_ProjMuLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The multiplication map of projective spaces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] MvPolynomial.gradedAlgebra ULift.algebra'

/-- The projective line over a quasi-compact scheme is quasi-compact. Registered as an instance. -/
instance instCompactSpaceCarrierCarrierCommRingCatP1W (W : Scheme.{0}) [CompactSpace W] : CompactSpace (P1W W) :=
  QuasiCompact.compactSpace_of_compactSpace (P1W.π W)

/-- The projective line over a quasi-separated scheme is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedSpaceCarrierCarrierCommRingCatP1W (W : Scheme.{0}) [QuasiSeparatedSpace W] : QuasiSeparatedSpace (P1W W) :=
  quasiSeparatedSpace_of_quasiSeparated (P1W.π W)

/-- The projective line over `ℤ` is the projective space of dimension 1 over `ℤ`. -/
def eP1 : P1 (ULift.{0} ℤ) ≅ PS (ULift.{0} ℤ) 1 := isoProj (ULift.{0} ℤ)

variable (O : Type) [CommRing O] (N : ℕ)

lemma isPullback_SP_P1 :
    IsPullback (p₂ O N ≫ ProjSpace.map (ULift.{0} ℤ) O 1 ≫ eP1.inv) (p₁ O N)
      (P1.π (ULift.{0} ℤ)) (toSZ (PS O N)) := by
  have h := (IsPullback.of_hasPullback (ProjSpace.π O N) (ProjSpace.π O 1)).flip.paste_horiz
    (ProjSpace.isPullback_map (ULift.{0} ℤ) O 1)
  refine h.of_iso (Iso.refl _) eP1.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · simp
  · exact SZ_hom_ext _ _
  · exact SZ_hom_ext _ _

/-- `ℙ^N_O × ℙ¹` as the projective line over `ℙ^N_O`. -/
def eSP : SP O N ≅ P1W (PS O N) :=
  (isPullback_SP_P1 O N).isoIsPullback _ _ (P1W.isPullback (PS O N))

lemma eSP_hom_π : (eSP O N).hom ≫ P1W.π (PS O N) = p₁ O N :=
  IsPullback.isoIsPullback_hom_snd _ _ _ _

variable {O' : Type} [CommRing O'] [Algebra O O']

lemma isPullback_P1W_PS' :
    IsPullback (P1W.map (ProjSpace.map O O' N)) (P1W.π (PS O' N) ≫ ProjSpace.π O' N)
      (P1W.π (PS O N) ≫ ProjSpace.π O N) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) :=
  (P1W.isPullback_map (ProjSpace.map O O' N)).paste_vert (ProjSpace.isPullback_map O O' N)

/-- The base change of the multiplication map along `ℙ^{N+1}_{O'} ⟶ ℙ^{N+1}_O`. -/
abbrev Zμ : Scheme.{0} := pullback (μ O N) (ProjSpace.map O O' (N + 1))

/-- The projection from `Zμ` to `ℙ^N_O × ℙ¹`. -/
abbrev gμ : Zμ O N (O' := O') ⟶ SP O N := pullback.fst _ _

lemma isPullback_Zμ :
    IsPullback (gμ O N (O' := O') ≫ (eSP O N).hom)
      (pullback.snd (μ O N) (ProjSpace.map O O' (N + 1)) ≫ ProjSpace.π O' (N + 1))
      (P1W.π (PS O N) ≫ ProjSpace.π O N) (Spec.map (CommRingCat.ofHom (algebraMap O O'))) := by
  have h := (IsPullback.of_hasPullback (μ O N) (ProjSpace.map O O' (N + 1))).paste_vert
    (ProjSpace.isPullback_map O O' (N + 1))
  refine h.of_iso (Iso.refl _) (eSP O N) (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_ (by simp)
  rw [Iso.refl_hom, Category.comp_id, μ_π, ← Category.assoc, eSP_hom_π]

/-- `Zμ` as the projective line over `ℙ^N_{O'}`. -/
def eZμ : Zμ O N (O' := O') ≅ P1W (PS O' N) :=
  (isPullback_Zμ O N).isoIsPullback _ _ (isPullback_P1W_PS' O N)

lemma eZμ_comm : gμ O N (O' := O') ≫ (eSP O N).hom =
    (eZμ O N).hom ≫ P1W.map (ProjSpace.map O O' N) :=
  (IsPullback.isoIsPullback_hom_fst _ _ _ _).symm

lemma infinite_of_isSepClosed (K : Type*) [Field K] [IsSepClosed K] : Infinite K := by
  by_contra h
  have : Finite K := not_infinite_iff_finite.1 h
  have : IsAlgClosed K := IsSepClosed.isAlgClosed_of_perfectField K
  exact h inferInstance

lemma exists_lam [IsLocalRing O] [Infinite (IsLocalRing.ResidueField O)] (n : ℕ) :
    ∃ lam : Fin n → O, ∀ s t, s ≠ t → IsUnit (lam s - lam t) := by
  let e := Infinite.natEmbedding (IsLocalRing.ResidueField O)
  choose lam hlam using fun t : Fin n ↦ IsLocalRing.residue_surjective (e t)
  refine ⟨lam, fun s t hst ↦ (IsLocalRing.residue_ne_zero_iff_isUnit _).1 ?_⟩
  rw [map_sub, hlam, hlam, sub_ne_zero]
  exact fun h ↦ hst (Fin.ext (e.injective h))

end WeilConjectures.TraceFormula.Proj


