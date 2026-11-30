-- Prove2me | Definitions.hex_ff.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrationOverCyclesLiftsLieLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrationOverCyclesLiftsLieLatticeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:53:30.307136+00:00
-- url     : https://prove2.me/theorems/ffab55b9-7c76-59cb-b2be-898c1cfcf0e8
-- title:
--   Integration Over Cycles Lifts Lie Lattice Statement
-- statement:
--   Definitions and structural lemmas for Integration Over Cycles Lifts Lie Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegrationOverCyclesLiftsLieLatticeStatement.lean

import Mathlib
import Definitions.hex_fb.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrationOverCyclesLiftsLieLattice
import Definitions.hex_4a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GaussManinPeriods_87e8c78d9b49c53c
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_49.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticChartsRealizationCompPointEq
import Definitions.hex_67.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FstTszeSec
import Definitions.hex_55.hex_91.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodHom
import Definitions.hex_37.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DpExpEqSumRangeOfVanish
import Definitions.hex_e8.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DividedPowerFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj Filter Topology TopologicalSpace TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.AnPer
attribute [local instance] Over.cartesianMonoidalCategory


