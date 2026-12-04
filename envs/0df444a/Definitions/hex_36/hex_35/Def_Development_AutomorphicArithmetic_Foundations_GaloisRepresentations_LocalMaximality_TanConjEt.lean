-- Prove2me | Definitions.hex_36.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TanConjEt
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_LocalMaximality_TanConjEt
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T01:57:14.016566+00:00
-- url     : https://prove2.me/theorems/36359e4b-ac39-5617-9f6a-23d112d250c7
-- title:
--   Tan Conj Et
-- statement:
--   Definitions and structural lemmas for Tan Conj Et, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/LocalMaximality/TanConjEt.lean

import Mathlib
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_a5.hex_be.Def_Development_AutomorphicArithmetic_KaehlerVanishing_DerivationEqOfFormallyEtaleOfEvaluationEq
import Definitions.hex_26.hex_7f.Def_Development_AutomorphicArithmetic_KaehlerVanishing_KaehlerFunctionalVanishingOfLocalizationAtPrime
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.HodgeCoh GlobalTheory.CechDR KaehlerDifferential GlobalTheory.W1
namespace UpperTheory.Gal.productCup_of_system
end UpperTheory.Gal.productCup_of_system
namespace UpperTheory.Gal.productCup_of_system
noncomputable def pb {Z Y : Scheme.{0}} (c : Y ⟶ Z) (U : Z.Opens) (y0 : Y) (h : y0 ∈ c ⁻¹ᵁ U) :
    Γ(Z, U) →+* Y.presheaf.stalk y0 :=
  (Y.presheaf.germ (c ⁻¹ᵁ U) y0 h).hom.comp (c.app U).hom
end UpperTheory.Gal.productCup_of_system


