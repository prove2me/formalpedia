-- Prove2me | Definitions.hex_82.hex_39.Def_WeilConjectures_PoincareDuality_TraceFKOpen
-- name    : WeilConjectures_PoincareDuality_TraceFKOpen
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:33:19.767344+00:00
-- url     : https://prove2.me/theorems/8239bb52-e99b-59c0-9ed5-63b661b7fb9a
-- title:
--   Traces on an open from generator traces
-- statement:
--   `generatorTraceLevels`, `openTraceLevels`: from a system of generator traces, the compatible system $H^{2d}_c(U,\Lambda_\nu)\to\Lambda_\nu$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_9d.Def_WeilConjectures_PoincareDuality_CurveTraceAux
import Definitions.hex_1c.hex_d1.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDefs

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Traces on an open from generator traces -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale

open WeilConjectures.TraceFormula.Assembly (iotaLam)

set_option backward.isDefEq.respectTransparency.types false

namespace WeilConjectures.PoincareDuality.TraceFK

/-- The traces of a generator sheaf at all levels. -/
def generatorTraceLevels (ℓ : ℕ) [Fact ℓ.Prime] {U P V : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (d : ℕ) (a : V ⟶ U) [Etale a]
    (T : GeneratorTraces ℓ j d) :
    CurveTr.Dsh ℓ V ⋙ (shriek a ⋙ compactH j (2 * d)) ⟶ CurveTr.Lseq ℓ :=
  NatTrans.ofSequence (fun ν ↦ T.tr a ν) (by
    intro ν
    have hL : (CurveTr.Lseq ℓ).map (homOfLE (ν.le_add_right 1)) = iotaLam.{0} ℓ ν :=
      Functor.ofSequence_map_homOfLE_succ _ ν
    simp only [Functor.comp_map, hL]
    change (compactH j (2 * d)).map ((shriek a).map ((Const V).map (iotaLam.{0} ℓ ν))) ≫
      T.tr a (ν + 1) = T.tr a ν ≫ iotaLam.{0} ℓ ν
    exact T.levels a ν)

/-- The compatible system `H^{2d}_c(U, Λ_ν) ⟶ Λ_ν` given by generator traces. -/
def openTraceLevels (ℓ : ℕ) [Fact ℓ.Prime] {U P : Scheme.{0}}
    (j : U ⟶ P) [IsOpenImmersion j] (d : ℕ) (T : GeneratorTraces ℓ j d) :
    CurveTr.Dsh ℓ U ⋙ compactH j (2 * d) ⟶ CurveTr.Lseq ℓ :=
  Functor.whiskerLeft (CurveTr.Dsh ℓ U)
    (Functor.isoWhiskerRight (shriekIdIso U) (compactH j (2 * d)) ≪≫ Functor.leftUnitor _).inv ≫
    generatorTraceLevels ℓ j d (𝟙 U) T

end WeilConjectures.PoincareDuality.TraceFK


