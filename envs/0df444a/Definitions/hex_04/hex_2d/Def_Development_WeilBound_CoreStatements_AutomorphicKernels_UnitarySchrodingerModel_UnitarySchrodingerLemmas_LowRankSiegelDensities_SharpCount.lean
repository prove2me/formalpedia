-- Prove2me | Definitions.hex_04.hex_2d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SharpCount
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_SharpCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:02:12.771814+00:00
-- url     : https://prove2.me/theorems/042d3c88-a8a8-5e46-88e5-e13b7e32e87f
-- title:
--   Sharp Count
-- statement:
--   Definitions and structural lemmas for Sharp Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/LowRankSiegelDensities/SharpCount.lean

import Definitions.hex_c2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_LowRankSiegelDensities_OneVecBinaryMassOf
import Definitions.hex_03.hex_e6.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteFieldQuadraticFormPointCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix ComplexConjugate
noncomputable section
namespace PositivityTheory.PfSWUS.HMass.SC
open GlobalTheory.CompanionTheory.SW.QuadricCount
variable {k : Type} [Field k] [Fintype k] [DecidableEq k]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end PositivityTheory.PfSWUS.HMass.SC
namespace PositivityTheory.PfSWUS.HMass
end PositivityTheory.PfSWUS.HMass


