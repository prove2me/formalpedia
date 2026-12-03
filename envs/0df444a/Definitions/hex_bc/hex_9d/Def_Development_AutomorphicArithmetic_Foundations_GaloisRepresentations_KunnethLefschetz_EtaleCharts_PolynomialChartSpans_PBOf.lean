-- Prove2me | Definitions.hex_bc.hex_9d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_PBOf
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_PBOf
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T01:25:32.171745+00:00
-- url     : https://prove2.me/theorems/bc9de157-8a67-5567-ba40-4dfef1d1dd2e
-- title:
--   PBOf
-- statement:
--   Definitions and structural lemmas for PBOf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/PBOf.lean

import Definitions.hex_93.hex_a6.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_LineUnitBunF
import Definitions.hex_ce.hex_1e.Def_Development_AutomorphicArithmetic_WhittakerHecke_QuasiIsoChainsOfCechConditionOfLocallySurjective
import Definitions.hex_80.hex_bc.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataExistsUniqueSimplexOfVertices
import Definitions.hex_14.hex_74.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataCechExistsUniqueSimplexOfVertices
import Definitions.hex_b9.hex_54.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataIsLocallySurjectiveEtale
import Definitions.hex_a4.hex_40.Def_Development_AutomorphicArithmetic_WhittakerHecke_ProjBundleDataBundleIsLocallySurjectiveEtale
import Definitions.hex_5d.hex_89.Def_Development_AutomorphicArithmetic_WhittakerHecke_FirstChernClassProjBundleLineOfTwistEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CrystallineSemistableComparison CrystallineSemistableComparison.Onto Simplicial UpperTheory.Gal.KunnethLefschetz UpperTheory.Gal.KunnethLefschetz.G


