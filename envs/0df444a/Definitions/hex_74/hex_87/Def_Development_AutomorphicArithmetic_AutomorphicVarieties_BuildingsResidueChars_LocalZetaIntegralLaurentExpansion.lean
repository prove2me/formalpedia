-- Prove2me | Definitions.hex_74.hex_87.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocalZetaIntegralLaurentExpansion
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_LocalZetaIntegralLaurentExpansion
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-19T05:55:21.907889+00:00
-- url     : https://prove2.me/theorems/748783d7-f9d2-5996-a184-ea56a846cfef
-- title:
--   Local Zeta Integral Laurent Expansion
-- statement:
--   Definitions and structural lemmas for Local Zeta Integral Laurent Expansion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/LocalZetaIntegralLaurentExpansion.lean

import Definitions.hex_bd.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_GammaLaurentFactors_LaurentBlockInduction_LdDefs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Parabolic
open GroundTheory.Automorphic.GodementJacquet
open scoped NNReal Classical ValuativeRel
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL


