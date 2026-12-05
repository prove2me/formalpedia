-- Prove2me | Definitions.hex_e9.hex_b7.Def_WeilConjectures_P1Proper_StrictDescentProper
-- name    : WeilConjectures_P1Proper_StrictDescentProper
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:11:56.868863+00:00
-- url     : https://prove2.me/theorems/e9b7eeb3-971c-54b0-b651-0fb64d67fa81
-- title:
--   Finitely generated subalgebras of the strict henselization
-- statement:
--   For a ring $A$ and a geometric point $\bar s:\operatorname{Spec}\Omega\to\operatorname{Spec}A$ ($\Omega$ separably closed), $O^{sh}$ is the strict henselization at $\bar s$, with maximal ideal $\mathfrak m^{sh}$ and residue field $\kappa$. An affine étale neighbourhood of $\bar s$ (Lean `ANbhd s`) is an étale $A$-algebra $R$ with $\psi:R\to\Omega$ compatible with $\bar s$; $\mathfrak q=\ker\psi$, $B=R_{\mathfrak q}$, and $B^h$ is the henselization of $(B,\mathfrak m_B)$. The file introduces `intCone` (the cone from $\mathbb Z$ over the diagram of étale neighbourhoods) and proves: every finitely generated subring of $O^{sh}$ factors through some étale algebra $R$; $\operatorname{Spec}O^{sh}\to\operatorname{Spec}B$ is surjective, flat and quasi-compact; cartesian squares descend along factorizations.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 33.2 (tag 03PS) and Lemma 33.1 (tag 04HX), p. 45. Stacks Project, chapter Limits of Schemes (chapter PDF compiled 2026-07-14), Lemma 13.3 (tag 0A0P), p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e1.hex_3a.Def_WeilConjectures_P1Proper_StrictDescentLevel

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finitely generated subalgebras of the strict henselization -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry IsLocalRing

namespace WeilConjectures.P1Proper.StrictDescent

open WeilConjectures.Etale WeilConjectures.Etale.HenselNoeth WeilConjectures.Etale.Henselization WeilConjectures.ArtinApprox WeilConjectures.P1Proper.ApproxE6 WeilConjectures.P1Proper.LimitDescent

set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

lemma isPullback_descend {X X'' Y Z W : Scheme.{0}} {f : X ⟶ Y} {f'' : X'' ⟶ W} {a'' : X ⟶ X''}
    {b : Y ⟶ W} (sq : IsPullback a'' f f'' b) (c : Z ⟶ W) (d : Y ⟶ Z) (hb : b = d ≫ c) :
    IsPullback (pullback.lift a'' (f ≫ d) (by rw [sq.w, hb, Category.assoc])) f
      (pullback.snd f'' c) d :=
  IsPullback.of_right (by rw [pullback.lift_fst, ← hb]; exact sq) (pullback.lift_snd _ _ _)
    (IsPullback.of_hasPullback f'' c)

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ Spec (.of A))

/-- The cone from `ℤ` over the diagram of étale neighbourhoods. -/
def intCone : (Functor.const (Nbhd s)ᵒᵖ).obj (CommRingCat.of ℤ) ⟶ shDiagram s where
  app _ := CommRingCat.ofHom (Int.castRingHom _)
  naturality _ _ _ := CommRingCat.hom_ext (RingHom.ext_int _ _)

theorem exists_factor_subalgebra (T : Subalgebra ℤ (OSh s)) (hT : T.FG) :
    ∃ (N : ANbhd s) (θ : T →+* N.R), N.ι.hom.comp θ = T.val.toRingHom := by
  have : Algebra.FiniteType ℤ T := (Subalgebra.fg_iff_finiteType _).mp hT
  have : Algebra.FinitePresentation ℤ T := Algebra.FinitePresentation.of_finiteType.mp this
  have hf : (CommRingCat.ofHom (algebraMap ℤ T)).hom.FinitePresentation :=
    RingHom.finitePresentation_algebraMap.mpr this
  obtain ⟨i, g', -, hg'⟩ := RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
    (CommRingCat.of ℤ) (shDiagram s) (intCone s) (CommRingCat.ofHom (algebraMap ℤ T))
    (colimit.cocone (shDiagram s)) (colimit.isColimit _) hf (CommRingCat.ofHom T.val.toRingHom)
    (fun _ ↦ CommRingCat.hom_ext (RingHom.ext_int _ _))
  obtain ⟨R, g, _, ψ, h, ⟨c⟩⟩ := exists_specNbhd s i.unop
  obtain ⟨φ, rfl⟩ := Spec.map_surjective g
  let N : ANbhd s := ⟨R, φ, ψ, h⟩
  refine ⟨N, (g' ≫ (shDiagram s).map c.op ≫ (Scheme.ΓSpecIso R).hom).hom, ?_⟩
  have e : (g' ≫ (shDiagram s).map c.op ≫ (Scheme.ΓSpecIso R).hom) ≫ N.ι =
      CommRingCat.ofHom T.val.toRingHom := by
    rw [hg']
    simp only [Category.assoc]
    exact congrArg (g' ≫ ·) (map_ιR s R (Spec.map φ) ψ h c)
  exact congrArg CommRingCat.Hom.hom e

variable {s}

lemma specMap_toOSh_eq (N : ANbhd s) :
    Spec.map (CommRingCat.ofHom N.toOSh) =
      Spec.map (CommRingCat.ofHom N.toOShh.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap N.B N.Bh)) := by
  rw [specMap_comp_specMap, N.toOShh_comp]

lemma surjective_flat_qc_toOSh (N : ANbhd s) :
    (@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme.{0})
      (Spec.map (CommRingCat.ofHom N.toOSh)) := by
  have h := (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom N.toOSh)).mpr
    N.faithfullyFlat_toOSh
  exact ⟨⟨h.2, h.1⟩, inferInstance⟩

end WeilConjectures.P1Proper.StrictDescent


