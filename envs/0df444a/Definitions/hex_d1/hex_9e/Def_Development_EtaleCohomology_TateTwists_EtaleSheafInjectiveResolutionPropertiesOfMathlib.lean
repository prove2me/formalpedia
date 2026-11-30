-- Prove2me | Definitions.hex_d1.hex_9e.Def_Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionPropertiesOfMathlib
-- name    : Development_EtaleCohomology_TateTwists_EtaleSheafInjectiveResolutionPropertiesOfMathlib
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T20:46:33.68622+00:00
-- url     : https://prove2.me/theorems/d19e3236-03f6-5a95-9411-07a647c7b1ba
-- title:
--   Etale Sheaf Injective Resolution Properties Of Mathlib
-- statement:
--   Definitions and structural lemmas for Etale Sheaf Injective Resolution Properties Of Mathlib, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleSheafInjectiveResolutionPropertiesOfMathlib.lean

import Definitions.hex_98.hex_a5.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
namespace LateralTheory.EtaleFoundations.ResBasicPf
variable {R : Type} [CommRing R]
noncomputable def descH {F G : Shv R} (φ : F ⟶ G) :
    InjectiveResolution.Hom (injectiveResolution F) (injectiveResolution G) φ :=
  ⟨InjectiveResolution.desc φ (injectiveResolution G) (injectiveResolution F),
    HomologicalComplex.congr_hom (InjectiveResolution.desc_commutes φ (injectiveResolution G) (injectiveResolution F)) 0⟩
end LateralTheory.EtaleFoundations.ResBasicPf


