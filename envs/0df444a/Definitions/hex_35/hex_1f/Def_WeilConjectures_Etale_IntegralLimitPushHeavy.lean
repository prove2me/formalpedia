-- Prove2me | Definitions.hex_35.hex_1f.Def_WeilConjectures_Etale_IntegralLimitPushHeavy
-- name    : WeilConjectures_Etale_IntegralLimitPushHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:25.918565+00:00
-- url     : https://prove2.me/theorems/351fdc31-5040-54b6-bd40-9e88080f47be
-- title:
--   Pushforward along an integral morphism is exact on étale sheaves
-- statement:
--   For an integral morphism $f:Y\to X$, $f_*$ on abelian étale sheaves preserves epimorphisms, homology and finite colimits (instances). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Integral pushforward is exact; auxiliary instances of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_1c.hex_a5.Thm_WeilConjectures_Etale_pushforward_isLocallySurjective_integral
import Definitions.hex_4c.hex_06.Def_WeilConjectures_Etale_IntegralLimitPush

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushforward along an integral morphism is exact on étale sheaves -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [IsIntegralHom f]

/-- Pushforward along an integral morphism preserves epimorphisms. Registered as an instance. -/
instance pushforward_preservesEpimorphisms_integral :
    (smallEtalePushforward f).PreservesEpimorphisms := by
  constructor
  intro G G'' φ hφ
  rw [← Sheaf.isLocallySurjective_iff_epi'] at hφ ⊢
  exact pushforward_isLocallySurjective_integral f φ

/-- Pushforward along an integral morphism preserves homology. Registered as an instance. -/
instance pushforward_preservesHomology_integral : (smallEtalePushforward f).PreservesHomology := by
  have : PreservesFiniteLimits (smallEtalePushforward f) := inferInstance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Pushforward along an integral morphism preserves finite colimits. Registered as an instance. -/
instance pushforward_preservesFiniteColimits_integral :
    PreservesFiniteColimits (smallEtalePushforward f) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end WeilConjectures.Etale


