-- Prove2me | Definitions.hex_08.hex_0b.Def_WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
-- name    : WeilConjectures_Etale_ShriekFiniteEtaleHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:13:05.094613+00:00
-- url     : https://prove2.me/theorems/080b03ae-1c9b-5854-9ab2-7c9fa7ec2760
-- title:
--   $e_!=e_*$ for a clopen immersion, and the trace data for a finite étale map
-- statement:
--   For $e$ open and closed, `alpha e` is an isomorphism (instances), giving `clopenIso e`: $e_!\cong e_*$. For $\pi:Y\to X$ finite étale with diagonal $\Delta:Y\to Y\times_XY$ (open and closed): `betaNat π`, `psi π`: the unit $\mathrm{id}\to\pi^{*}\pi_*$ built from the diagonal, `theta π`: the induced $\pi_!\to\pi_*$; `psi` kills sections supported off the diagonal (`psi_cV`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.7 (tag 03S7): $j_!\to j_*$ is an isomorphism for $j$ finite étale, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ed.hex_85.Def_WeilConjectures_Etale_FiniteBaseChangeHeavy
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # $e_!=e_*$ for a clopen immersion, and the trace data for a finite étale map -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ShriekFin

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Clopen

variable {A B : Scheme.{0}} (e : A ⟶ B) [IsOpenImmersion e] [IsClosedImmersion e]

lemma isZero_pullback_jCompl_pushforward (N : SmallEtaleAbelianSheaf A) :
    IsZero ((smallEtalePullback (jCompl e)).obj ((smallEtalePushforward e).obj N)) := by
  refine IsZero.of_iso ?_ ((bcIso (IsPullback.of_hasPullback e (jCompl e))).app N)
  exact (smallEtalePushforward (pullback.snd e (jCompl e))).map_isZero
    (isZero_of_isEmpty_scheme _)

/-- For a clopen immersion `e_! ⟶ e_*` is an isomorphism on each sheaf. Registered as an instance. -/
instance isIso_alpha_app (N : SmallEtaleAbelianSheaf A) : IsIso ((alpha e).app N) := by
  refine TraceFormula.Finiteness.isIso_of_restr_of_pullback e (jCompl e) (clopen_cover e) _ ?_ ?_
  · have h : (shriekAdj e).unit.app N ≫ (restr e).map ((alpha e).app N) = (rho e).inv.app N := by
      have h0 := ((shriekAdj e).homEquiv _ _).apply_symm_apply ((rho e).inv.app N)
      rw [Adjunction.homEquiv_unit] at h0
      rw [alpha_app_eq]
      exact h0
    have : IsIso ((shriekAdj e).unit.app N ≫ (restr e).map ((alpha e).app N)) := by
      rw [h]; infer_instance
    exact IsIso.of_isIso_comp_left ((shriekAdj e).unit.app N) _
  · have hs : IsZero ((smallEtalePullback (jCompl e)).obj ((shriek e).obj N)) :=
      isZero_pullback_shriek e (jCompl e) N
    have ht : IsZero ((smallEtalePullback (jCompl e)).obj ((smallEtalePushforward e).obj N)) := by
      refine IsZero.of_iso ?_ ((bcIso (IsPullback.of_hasPullback e (jCompl e))).app N)
      exact (smallEtalePushforward (pullback.snd e (jCompl e))).map_isZero
        (isZero_of_isEmpty_scheme _)
    exact ⟨⟨0, hs.eq_of_src _ _, ht.eq_of_src _ _⟩⟩

/-- For a clopen immersion `e_! ⟶ e_*` is an isomorphism. Registered as an instance. -/
instance instIsIsoFunctorSmallEtaleAbelianSheafAlpha : IsIso (alpha e) := NatIso.isIso_of_isIso_app _

/-- `e_! ≅ e_*` for an open and closed immersion. -/
def clopenIso : shriek e ≅ smallEtalePushforward e := asIso (alpha e)

end Clopen

section Theta

variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

/-- The map from the pushforward along the diagonal to the restriction along the second projection. -/
def betaNat : smallEtalePushforward (pullback.diagonal π) ⟶ restr (pullback.snd π π) :=
  (clopenIso (pullback.diagonal π)).inv ≫
    Functor.whiskerRight (gamS π) (shriek (pullback.diagonal π)) ≫
    Functor.whiskerLeft (restr (pullback.snd π π)) (shriekAdj (pullback.diagonal π)).counit

/-- The unit `id ⟶ π^* π_*` for a finite étale `π`, built from the diagonal. -/
def psi : 𝟭 (SmallEtaleAbelianSheaf Y) ⟶ smallEtalePushforward π ⋙ restr π :=
  Anu π ≫ Functor.whiskerRight (betaNat π) (smallEtalePushforward (pullback.fst π π)) ≫
    (restrPushforwardIso π π).inv

/-- The natural map `π_! ⟶ π_*` for a finite étale `π`. -/
def theta : shriek π ⟶ smallEtalePushforward π where
  app F := (shriek π).map ((psi π).app F) ≫ (shriekAdj π).counit.app _
  naturality F G g := by
    have h1 := (psi π).naturality g
    have h2 := (shriekAdj π).counit.naturality ((smallEtalePushforward π).map g)
    simp only [Functor.id_map, Functor.comp_map] at h1 h2
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, h1, Functor.map_comp_assoc, h2]

lemma betaNat_app (F : SmallEtaleAbelianSheaf Y) :
    (betaNat π).app F = (clopenIso (pullback.diagonal π)).inv.app F ≫
      (shriek (pullback.diagonal π)).map ((gamS π).app F) ≫
        (shriekAdj (pullback.diagonal π)).counit.app ((restr (pullback.snd π π)).obj F) := rfl

lemma psi_apply (F : SmallEtaleAbelianSheaf Y) (V : Y.Etale) (a : ToType (F.obj.obj (op V))) :
    ((psi π).app F).hom.app (op V) a = F.obj.map (eV π V).op
      (((betaNat π).app F).hom.app (op (Uo π V)) (F.obj.map (nV π V).op a)) := rfl

lemma rho_inv_betaNat (F : SmallEtaleAbelianSheaf Y) :
    (rho (pullback.diagonal π)).inv.app F ≫
      (restr (pullback.diagonal π)).map ((betaNat π).app F) = (gamS π).app F := by
  have h1 : (rho (pullback.diagonal π)).inv.app F ≫
      (restr (pullback.diagonal π)).map ((clopenIso (pullback.diagonal π)).inv.app F) =
      (shriekAdj (pullback.diagonal π)).unit.app F := by
    rw [← unit_restr_alpha, Category.assoc, ← Functor.map_comp]
    have : (alpha (pullback.diagonal π)).app F ≫ (clopenIso (pullback.diagonal π)).inv.app F =
        𝟙 _ := (clopenIso (pullback.diagonal π)).hom_inv_id_app F
    rw [this, CategoryTheory.Functor.map_id]
    exact Category.comp_id _
  rw [betaNat_app, Functor.map_comp, Functor.map_comp, ← Category.assoc, h1]
  erw [(shriekAdj _).unit_naturality_assoc, (shriekAdj _).right_triangle_components]
  exact Category.comp_id _

lemma isZero_restr_jCompl (F : SmallEtaleAbelianSheaf Y) :
    IsZero ((restr (jCompl (pullback.diagonal π))).obj
      ((smallEtalePushforward (pullback.diagonal π)).obj F)) :=
  (isZero_pullback_jCompl_pushforward (pullback.diagonal π) F).of_iso ((restrIsoPullback _).app _)

theorem psi_cV (F : SmallEtaleAbelianSheaf Y) (V : Y.Etale) (a : ToType (F.obj.obj (op V))) :
    F.obj.map (cV π V).op (((psi π).app F).hom.app (op V) a) = 0 := by
  rw [psi_apply, map_map_apply, cV_comp_eV]
  have hβ := (NatTrans.naturality_apply ((betaNat π).app F).hom
    ((etaleMapAdj (jCompl (pullback.diagonal π))).counit.app (Uo π V)).op
    (F.obj.map (nV π V).op a)).symm
  refine hβ.trans ?_
  rw [eq_zero_of_isZero (isZero_restr_jCompl π F) (op (CV π V))
    (((smallEtalePushforward (pullback.diagonal π)).obj F).obj.map
      ((etaleMapAdj (jCompl (pullback.diagonal π))).counit.app (Uo π V)).op
      (F.obj.map (nV π V).op a))]
  exact map_zero _

end Theta

end WeilConjectures.Etale.ShriekFin


