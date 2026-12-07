-- Prove2me | Definitions.hex_1c.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaRapidDecaySiegelSet
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaRapidDecaySiegelSet
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:52:14.966692+00:00
-- url     : https://prove2.me/theorems/1c2f9781-64da-5a68-b71a-8f7760048d90
-- title:
--   Theta Rapid Decay Siegel Set
-- statement:
--   Definitions and structural lemmas for Theta Rapid Decay Siegel Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaRapidDecaySiegelSet.lean

import Mathlib
import Definitions.hex_87.hex_79.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__WeilThetaConvergence_fa24687589fc1f8b
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_71.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralSiegelConeInvModulusLtTopWeilStatement
import Definitions.hex_31.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompactAdele
import Definitions.hex_2f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelDomainReduction
import Definitions.hex_22.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSumDecayBoundStatement
import Definitions.hex_79.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerCoordinatesBoundStatement
import Definitions.hex_d0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactAdelicDenominatorStatement
import Definitions.hex_eb.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InversePointTorusScalingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.SiegelFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilCount
open NumberField IsDedekindDomain Matrix
end GlobalTheory.CompanionTheory.WeilCount
end


