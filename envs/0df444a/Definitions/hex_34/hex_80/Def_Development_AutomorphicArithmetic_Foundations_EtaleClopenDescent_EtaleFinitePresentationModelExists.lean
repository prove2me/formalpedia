-- Prove2me | Definitions.hex_34.hex_80.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleFinitePresentationModelExists
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_EtaleFinitePresentationModelExists
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T20:25:11.453531+00:00
-- url     : https://prove2.me/theorems/3480afae-56e9-5f50-b9b6-0e88b8c33882
-- title:
--   Etale Finite Presentation Model Exists
-- statement:
--   Definitions and structural lemmas for Etale Finite Presentation Model Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/EtaleFinitePresentationModelExists.lean

import Mathlib
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
import Definitions.hex_b2.hex_7f.Def_Development_EtaleCohomology_EtaleSheaves_SysFMPfSys
import Definitions.hex_7b.hex_a2.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IntegralClosureRangeIsLocalizationIdempotent
import Definitions.hex_1b.hex_d9.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_MonoFlatOfAffineAppLEFlatEpi
import Definitions.hex_2a.hex_3e.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_IsCompactOpenEqBasicOpenIdempotentOfProdACF
import Definitions.hex_8b.hex_94.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIdempotentSubmonoidIsLocalizationAway
import Definitions.hex_8b.hex_04.Def_Development_AutomorphicArithmetic_CommutativeAlgebra_ExistsIdempotentSubmonoidIsLocalizationAtPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.BuildCut TopologicalSpace
namespace UpperTheory.Cb
def rho (R : Type) [CommRing R] (V : (Spec (CommRingCat.of R)).Opens) : R →+* Γ(Spec (CommRingCat.of R), V) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).inv ≫ (Spec (CommRingCat.of R)).presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom
end UpperTheory.Cb
end


