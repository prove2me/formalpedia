-- Prove2me | Definitions.hex_30.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInverseRootBundleSymmetric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiInverseRootBundleSymmetric
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T03:35:29.62532+00:00
-- url     : https://prove2.me/theorems/30af4481-ee57-57ba-b306-a39607ce8019
-- title:
--   Quasi Inverse Root Bundle Symmetric
-- statement:
--   Definitions and structural lemmas for Quasi Inverse Root Bundle Symmetric, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiInverseRootBundleSymmetric.lean

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_cc.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoOfPullbackQuasiInverseIsogenyTrivialAxes
import Definitions.hex_38.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescendedBirigidifiedBundleSymmetric
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Hecke GlobalTheory.UPel.HT.ES
namespace GlobalTheory.QuasiInvPull
end GlobalTheory.QuasiInvPull


