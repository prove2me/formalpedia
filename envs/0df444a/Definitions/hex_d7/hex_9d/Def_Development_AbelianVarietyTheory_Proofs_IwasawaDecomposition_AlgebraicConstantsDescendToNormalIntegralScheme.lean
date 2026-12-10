-- Prove2me | Definitions.hex_d7.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicConstantsDescendToNormalIntegralScheme
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicConstantsDescendToNormalIntegralScheme
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T10:56:15.11794+00:00
-- url     : https://prove2.me/theorems/d79d91ba-b642-53d7-9a71-4895addfeaac
-- title:
--   Algebraic Constants Descend To Normal Integral Scheme
-- statement:
--   Definitions and structural lemmas for Algebraic Constants Descend To Normal Integral Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicConstantsDescendToNormalIntegralScheme.lean

import Mathlib
import Definitions.hex_fd.hex_27.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsEqnIffGeneratesAtInv
import Definitions.hex_92.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModificationLineBundleGlobalSectionsDimPullEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ConstDescent
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory.Cartier
end GlobalTheory.ConstDescent


