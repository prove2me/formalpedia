-- Prove2me | Definitions.hex_e0.hex_1b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlockTriangularMemMinimalParabolic
-- name    : CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_BlockTriangularMemMinimalParabolic
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:38:41.691345+00:00
-- url     : https://prove2.me/theorems/e01b90e8-e06d-5c40-bcb6-6ab07f84ac39
-- title:
--   Block Triangular Mem Minimal Parabolic
-- statement:
--   Definitions and structural lemmas for Block Triangular Mem Minimal Parabolic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/SpectralGeometry/LocalGlobalProofs/StableLattices/BlockTriangularMemMinimalParabolic.lean

import Mathlib
import Definitions.hex_47.hex_8e.Def_CompanionTheory_ThickeningEstimates_LieGroupReduction_SiegelCore
import Definitions.hex_49.hex_6f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsLevi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet CompanionTheory.ThKR GlobalTheory.CompanionTheory.KFin
open Formalism.UG (cT)
open scoped TensorProduct
noncomputable section
namespace GlobalTheory.CompanionTheory.KFin.LeviPt
section Abstract
variable {K : Type} [CommRing K] (c : K →+* K)
end Abstract
section Place
end Place
end GlobalTheory.CompanionTheory.KFin.LeviPt


