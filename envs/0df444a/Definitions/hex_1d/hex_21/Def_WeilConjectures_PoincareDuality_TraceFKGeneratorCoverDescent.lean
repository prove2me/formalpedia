-- Prove2me | Definitions.hex_1d.hex_21.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorCoverDescent
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorCoverDescent
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:41:56.688393+00:00
-- url     : https://prove2.me/theorems/1d21ebc3-9826-5bc8-a256-9852680bbdc7
-- title:
--   Descent of maps out of generator sheaves
-- statement:
--   Maps out of the generator sheaves of a covering family that agree on overlaps descend uniquely.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ae.hex_34.Def_WeilConjectures_Etale_GeneratorSheaves

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Descent of maps out of generator sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem existsUnique_genCoverDesc {U : Scheme.{0}} {V : U.Etale}
    {I : Type} {W : I → U.Etale} (a : ∀ i, W i ⟶ V)
    (ha : Sieve.ofArrows W a ∈ Scheme.smallEtaleTopology U V)
    {G : SmallEtaleAbelianSheaf U} (N : ℕ) (u : ∀ i, genSheaf (W i) N ⟶ G)
    (hu : ∀ ⦃T : U.Etale⦄ ⦃i j : I⦄ (p : T ⟶ W i) (q : T ⟶ W j),
      p ≫ a i = q ≫ a j →
      G.obj.map p.op ((u i).hom.app (op (W i)) (eSec (W i) N)) =
        G.obj.map q.op ((u j).hom.app (op (W j)) (eSec (W j) N))) :
    ∃! v : genSheaf V N ⟶ G, ∀ i,
      G.obj.map (a i).op (v.hom.app (op V) (eSec V N)) =
        (u i).hom.app (op (W i)) (eSec (W i) N) := by
  let t (i : I) := (u i).hom.app (op (W i)) (eSec (W i) N)
  have hsh := (Presieve.isSheafFor_iff_generate (Presieve.ofArrows W a)).2
    (isSheaf_forget G _ ha)
  have ht : Presieve.Arrows.Compatible (G.obj ⋙ forget Ab) a t :=
    fun _ _ _ p q h ↦ hu p q h
  obtain ⟨s, hs, huniq⟩ := (Presieve.isSheafFor_arrows_iff _ _).1 hsh t ht
  have hN : N • s = 0 := by
    apply hsh.isSeparatedFor.ext
    rintro _ _ ⟨i⟩
    change G.obj.map (a i).op (N • s) = G.obj.map (a i).op 0
    have hi : N • t i = 0 := by
      simp only [t, ← map_nsmul, nsmul_eSec, map_zero]
    have hsi : G.obj.map (a i).op s = t i := hs i
    have hm := map_nsmul (G.obj.map (a i).op).hom N
      (show ToType (G.obj.obj (op V)) from s)
    change G.obj.map (a i).op (N • s) = N • G.obj.map (a i).op s at hm
    exact hm.trans ((congrArg (N • ·) hsi).trans (hi.trans (map_zero _).symm))
  refine ⟨gen s hN, ?_, ?_⟩
  · intro i
    rw [gen_app_eSec]
    exact hs i
  · intro v hv
    apply hom_ext_eSec
    rw [gen_app_eSec]
    exact huniq _ hv

end WeilConjectures.PoincareDuality.TraceFK


