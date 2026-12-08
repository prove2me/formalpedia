-- Prove2me | Definitions.hex_2f.hex_cf.Def_Common_AbelianSetting_specMap
-- name    : Common_AbelianSetting_specMap
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:42:16.084753+00:00
-- url     : https://prove2.me/theorems/2fcf0b04-304e-5554-86f9-d8742238a337
-- title:
--   Spec map of a ring homomorphism
-- statement:
--   An abbreviation for the morphism of spectra $\mathrm{Spec}\,S\to\mathrm{Spec}\,R$ induced by a ring homomorphism $R\to S$.
-- source:
--   alpo.ge/statements_only, EffectiveFaltingsCosets.lean:24 (identical copy shared by EffectiveFaltings.lean, EffectiveFaltingsCosets.lean, TorsionConjecture.lean)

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

noncomputable abbrev specMap (i : R →+* S) : Spec (.of S) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom i)


