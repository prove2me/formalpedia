-- Prove2me | Definitions.hex_79.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroTangentOfJacobianDerivsVanish
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroTangentOfJacobianDerivsVanish
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:58:32.598413+00:00
-- url     : https://prove2.me/theorems/79efd941-57e7-52fa-b5ad-d5a5cfb78cac
-- title:
--   Eq Zero Tangent Of Jacobian Derivs Vanish
-- statement:
--   Definitions and structural lemmas for Eq Zero Tangent Of Jacobian Derivs Vanish, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroTangentOfJacobianDerivsVanish.lean

import Mathlib
import Definitions.hex_20.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKSIffKsRel
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.CechPic GlobalTheory.TangentOrigin GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.FlagTan (dimFlag psiSet TIx IsTanFrame)
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TopForm
end GlobalTheory.TopForm
namespace GlobalTheory.CanonLB
open TopForm
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
end GlobalTheory.CanonLB


