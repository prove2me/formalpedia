-- Prove2me | Definitions.hex_7c.hex_a9.Def_WeilConjectures_CurveTrace_LccPushHeavy
-- name    : WeilConjectures_CurveTrace_LccPushHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:07:41.436403+00:00
-- url     : https://prove2.me/theorems/7ca9aa25-de38-5c35-8623-3adc9bdce60d
-- title:
--   Global sections of a locally constant sheaf embed into the coefficients
-- statement:
--   For a trivializing cover $\pi:U'\to U$ (finite, $U'$ connected): `TrivializingCover.H_push`: $H^q(U,\pi_*\pi^{*}L)\cong H^q(U',\pi^{*}L)$; `TrivializingCover.toCoeff`: $H^0(U,L)\to M$, injective. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 64.8 (tag 09BF): on a connected scheme a locally constant sheaf is locally isomorphic to a fixed constant sheaf, p. 101. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7b.hex_c0.Def_WeilConjectures_Etale_FiniteCohomologyHeavy
import Definitions.hex_db.hex_08.Def_WeilConjectures_CurveTrace_LccPush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of a locally constant sheaf embed into the coefficients -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale
open WeilConjectures.Etale.LocConstU

variable {X : Scheme.{0}}

variable {U : Scheme.{0}} {L : SmallEtaleAbelianSheaf U}

/-- Cohomology of the pushforward along a finite trivializing cover. -/
def TrivializingCover.H_push (t : TrivializingCover L) (q : ℕ) :
    ((smallEtalePushforward t.π).obj ((smallEtalePullback t.π).obj L)).H q ≃+
      ((smallEtalePullback t.π).obj L).H q := by
  have : IsFinite t.π := t.finite
  exact HFiniteEquiv t.π ((smallEtalePullback t.π).obj L) q

/-- The injective map from global sections to the coefficient group. -/
def TrivializingCover.toCoeff (t : TrivializingCover L) : L.H 0 →+ t.M := by
  have : ConnectedSpace t.U' := t.connected
  exact (locallyConstantConstAddEquiv t.M).toAddMonoidHom.comp
    ((H0Equiv t.U' t.M).toAddMonoidHom.comp
      ((t.H_coeff 0).toAddMonoidHom.comp
        ((t.H_push 0).toAddMonoidHom.comp
          (Sheaf.H.map ((smallEtalePullbackPushforwardAdjunction t.π).unit.app L) 0))))

theorem TrivializingCover.toCoeff_injective (t : TrivializingCover L) :
    Function.Injective (t.toCoeff) := by
  have : ConnectedSpace t.U' := t.connected
  have : IsFinite t.π := t.finite
  have : AlgebraicGeometry.Etale t.π := t.etale
  have hm : Mono ((smallEtalePullbackPushforwardAdjunction t.π).unit.app L) := t.mono_unit
  have hinj := injective_H_map_zero
    ((smallEtalePullbackPushforwardAdjunction t.π).unit.app L)
  exact (locallyConstantConstAddEquiv t.M).injective.comp
    ((H0Equiv t.U' t.M).injective.comp
      ((t.H_coeff 0).injective.comp
        ((t.H_push 0).injective.comp hinj)))

end WeilConjectures.CurveTrace


