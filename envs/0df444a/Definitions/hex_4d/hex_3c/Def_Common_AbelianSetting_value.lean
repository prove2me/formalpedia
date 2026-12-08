-- Prove2me | Definitions.hex_4d.hex_3c.Def_Common_AbelianSetting_value
-- name    : Common_AbelianSetting_value
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:18.223937+00:00
-- url     : https://prove2.me/theorems/4d3c5bd2-efc4-57c1-aa9f-a5c1032269a5
-- title:
--   Value of a section at a point
-- statement:
--   Given a morphism from $\mathrm{Spec}\,R$ to a scheme $Y$, an open $U$ and a section on $U$, returns the pulled back element of $R$ when the whole spectrum maps into $U$, and zero otherwise.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:27 (identical copy shared by EffectiveFaltings.lean, EffectiveFaltingsCosets.lean)

import Mathlib
import Definitions.hex_4e.hex_2e.Def_Common_AbelianSetting_Ground

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace Common
namespace AbelianSetting
open CategoryTheory AlgebraicGeometry MonObj NumberField IsDedekindDomain IntermediateField Height
    Module Matrix
variable {K : Ground} {R S : Type} [CommRing R] [CommRing S] {g h m n : ℕ}

open Classical in
noncomputable def value {Y : Scheme} (P : Spec (.of R) ⟶ Y) (U : Y.Opens) (s : Γ(Y, U)) : R :=
  if h : ⊤ ≤ P ⁻¹ᵁ U then (Scheme.ΓSpecIso (.of R)).hom (P.appLE U ⊤ h s) else 0


