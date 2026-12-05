-- Prove2me | Definitions.hex_60.hex_e6.Def_WeilConjectures_Etale_DivisorD
-- name    : WeilConjectures_Etale_DivisorD
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:07.59551+00:00
-- url     : https://prove2.me/theorems/60e6fe08-3563-5187-a3f7-b7e789592fb2
-- title:
--   The étale divisor sheaf of a smooth curve and the divisor map
-- statement:
--   Let $k$ be a separably closed field, $X$ an integral scheme and $c:X\to\operatorname{Spec}k$ smooth of relative dimension $1$.
--   - `Dq c`: the abelian sheaf on $X_{ét}$ whose sections over $V$ are the integer-valued functions on the $k$-points of $V$ lying over sections of $c$ that have finite support on every quasi-compact étale object over $V$.
--   - `divMap c`: the morphism $j_*\mathbb G_{m,\eta}\to$ `Dq c`, with $j:\operatorname{Spec}K(X)\to X$, sending a section to its divisor (order of vanishing at each point); the supports are finite over quasi-compact objects (`divMapP_finite`) and natural in $V$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 68.1 (tag 03RI): the fundamental exact sequence $0\to\mathbb G_{m,X}\to j_*\mathbb G_{m,\eta}\to\bigoplus_{x\in X_0}i_{x*}\mathbb Z\to 0$ on a smooth curve, p. 109. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ec.hex_a5.Def_WeilConjectures_Etale_DivisorKPoints

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The étale divisor sheaf of a smooth curve and the divisor map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale IsDedekindDomain

namespace WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [IsSepClosed k] {X : Scheme.{0}} (c : X ⟶ Spec (CommRingCat.of k))
  [IsIntegral X] [SmoothOfRelativeDimension 1 c]

lemma divMapP_naturality {V W : X.Etale} (h : W ⟶ V) (s : ToType ((Gpush X).obj.obj (op V))) :
    Cech.val ((divMapP c (kPts c)).hom.app (op W) ((Gpush X).obj.map h.op s)) =
      Cech.val ((divMapP c (kPts c)).hom.app (op V) s) ∘ (etalePt (kPts c)).map h := by
  have := congrArg (fun φ ↦ Cech.val (φ s)) ((divMapP c (kPts c)).hom.naturality h.op)
  exact this

include c in
lemma divMapP_finite (W : X.Etale) (hW : W ∈ @qcObj X) (s : ToType ((Gpush X).obj.obj (op W))) :
    (Function.support (Cech.val ((divMapP c (kPts c)).hom.app (op W) s))).Finite := by
  classical
  have := isLocallyNoetherian_of_curve c
  have hP := pointData_etale (P := kPts c) (X := X)
  have := chartIncl_isCoverDense c
  have hcov := (chartIncl X).is_cover_of_isCoverDense (Scheme.smallEtaleTopology X) W
  obtain ⟨ι, hι, Wj, fj, hWj, hfj, hcovj⟩ := hP.refine W hW _ hcov
  let S := fun j ↦ (hfj j).some
  have hsub : Function.support (Cech.val ((divMapP c (kPts c)).hom.app (op W) s)) ⊆
      ⋃ j, (etalePt (kPts c)).map (S j).map ''
        Function.support (Cech.val ((divMapP c (kPts c)).hom.app (op ((S j).obj.obj))
          ((Gpush X).obj.map (S j).map.op s))) := by
    intro w hw
    obtain ⟨W'', f'', hf'', w'', rfl⟩ := hP.jointly _ hcovj w
    obtain ⟨_, a, _, ⟨j⟩, rfl⟩ := hf''
    refine Set.mem_iUnion.2 ⟨j, (etalePt (kPts c)).map (S j).lift ((etalePt (kPts c)).map a w''),
      ?_, ?_⟩
    · rw [Function.mem_support, divMapP_naturality]
      simp only [Function.comp_apply, ← Functor.map_comp_apply]
      rw [Category.assoc, (S j).fac, Functor.map_comp_apply]
      exact hw
    · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, (S j).fac]
  refine Set.Finite.subset (Set.finite_iUnion fun j ↦ Set.Finite.image _ ?_) hsub
  rw [divMapP_app]
  exact (S j).obj.finite_ordAt_ne_zero (c := c) _

include c in
lemma divMapP_mem (V : X.Etale) (s : ToType ((Gpush X).obj.obj (op V))) :
    Cech.val ((divMapP c (kPts c)).hom.app (op V) s) ∈
      Cech.Dsub (etalePt (kPts c)) (@qcObj X) V := fun W h hW ↦ by
  rw [← divMapP_naturality]
  exact divMapP_finite c W hW _

/-- The étale divisor sheaf: locally finitely supported integer functions on rational points. -/
def Dq : SmallEtaleAbelianSheaf X :=
  haveI := isLocallyNoetherian_of_curve c
  Cech.Dsheaf (pointData_etale (P := kPts c) (X := X))

/-- The divisor map from the pushforward of `𝔾_m` at the generic point to the divisor sheaf. -/
def divMap : Gpush X ⟶ Dq c where
  hom :=
    { app := fun V ↦ AddCommGrpCat.ofHom
        { toFun := fun s ↦ Cech.mkD (Cech.val ((divMapP c (kPts c)).hom.app V s))
            (divMapP_mem c V.unop s)
          map_zero' := by
            apply Cech.val_injective
            change Cech.val ((divMapP c (kPts c)).hom.app V 0) = 0
            rw [map_zero]
            rfl
          map_add' := fun s t ↦ by
            apply Cech.val_injective
            have h := congrArg Cech.val (map_add ((divMapP c (kPts c)).hom.app V).hom s t)
            exact h }
      naturality := fun V W h ↦ by
        ext s
        apply Cech.val_injective
        exact divMapP_naturality c h.unop s }

lemma divMap_val (V : X.Etale) (s : ToType ((Gpush X).obj.obj (op V))) :
    Cech.val ((divMap c).hom.app (op V) s) = Cech.val ((divMapP c (kPts c)).hom.app (op V) s) :=
  rfl

end WeilConjectures.Etale


