-- Prove2me | Definitions.hex_6e.hex_4f.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsPolarizationDescentOfQuasiIsogeny
-- name    : Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_ExistsPolarizationDescentOfQuasiIsogeny
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T03:54:43.927612+00:00
-- url     : https://prove2.me/theorems/6e4fb307-5f08-5d99-abef-7cae3c6fff7f
-- title:
--   Exists Polarization Descent Of Quasi Isogeny
-- statement:
--   Definitions and structural lemmas for Exists Polarization Descent Of Quasi Isogeny, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/EtaleClopenDescent/ExistsPolarizationDescentOfQuasiIsogeny.lean

import Mathlib
import Definitions.hex_1e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuasiInv
import Definitions.hex_c2.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualAbelianScheme
import Definitions.hex_2c.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBirigidifiedKthRootPullbackBundleStatement
import Definitions.hex_dc.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BirigidifiedPullbackMulPairIsoTensorPowSqStatement
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleProdIsoOfPowIsoBirigidifiedStatement
import Definitions.hex_aa.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomKillsTorsionOfRoot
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


