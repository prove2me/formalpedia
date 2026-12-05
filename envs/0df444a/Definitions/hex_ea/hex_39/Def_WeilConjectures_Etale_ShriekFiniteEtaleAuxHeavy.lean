-- Prove2me | Definitions.hex_ea.hex_39.Def_WeilConjectures_Etale_ShriekFiniteEtaleAuxHeavy
-- name    : WeilConjectures_Etale_ShriekFiniteEtaleAuxHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:05.771194+00:00
-- url     : https://prove2.me/theorems/ea39c4c7-2ea3-5bba-9df9-385df9773b4d
-- title:
--   The trace of a finite étale morphism as a natural transformation
-- statement:
--   For $\pi:Y\to X$ finite étale, `traceNat π` is the trace $\pi_*\pi^{*}\to\mathrm{id}$ on abelian sheaves on $X_{ét}$, natural in the sheaf. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.7 (tag 03S7): $j_!\to j_*$ is an isomorphism for $j$ finite étale, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_81.hex_8c.Def_WeilConjectures_TraceFormula_FinitenessTraceHeavy2
import Definitions.hex_19.hex_ab.Def_WeilConjectures_Etale_ShriekFiniteEtaleAux

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The trace of a finite étale morphism as a natural transformation -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.ShriekFin

open WeilConjectures.Etale WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (π : Y ⟶ X) [Etale π] [IsFinite π]

/-- The trace `π_* π^* ⟶ id` of a finite étale morphism, as a natural transformation. -/
def traceNat : restr π ⋙ smallEtalePushforward π ⟶ 𝟭 (SmallEtaleAbelianSheaf X) where
  app N := trace π N
  naturality N N' φ := by
    ext ⟨W⟩ a
    change trApp π N' W (φ.hom.app _ a) = φ.hom.app (op W) (trApp π N W a)
    apply trApp_eq_of_isTr
    intro Ω _ _ s x
    have hT := isTr_trApp π N W a Ω s x
    have : Finite (FibPt π s) := fibPt_finite
    let g := ((Scheme.pointSmallEtale s).presheafFiber.map φ.hom).hom
    calc germ N' x (φ.hom.app (op W) (trApp π N W a))
        = g (germ N x (trApp π N W a)) :=
          ((Scheme.pointSmallEtale s).toPresheafFiber_naturality_apply φ.hom _ x _).symm
      _ = g (∑ᶠ t : FibPt π s, germ N (liftPtX π t x) a) := by rw [hT]
      _ = ∑ᶠ t : FibPt π s, g (germ N (liftPtX π t x) a) := map_finsum g (Set.toFinite _)
      _ = ∑ᶠ t : FibPt π s, germ N' (liftPtX π t x) (φ.hom.app _ a) :=
          finsum_congr fun t ↦
            (Scheme.pointSmallEtale s).toPresheafFiber_naturality_apply φ.hom _ _ _

lemma traceNat_app (N : SmallEtaleAbelianSheaf X) :
    (traceNat π).app N = trace π N := rfl

end WeilConjectures.Etale.ShriekFin


