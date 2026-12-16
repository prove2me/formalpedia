-- Prove2me | Definitions.hex_a4.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingMonomial
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingMonomial
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:28:53.050203+00:00
-- url     : https://prove2.me/theorems/a43c32df-f527-5852-aca0-66d79a656b54
-- title:
--   Matching Monomial
-- statement:
--   Definitions and structural lemmas for Matching Monomial, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingMonomial.lean

import Mathlib
import Definitions.hex_32.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousPull
import Definitions.hex_8b.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureConjugation
import Definitions.hex_5e.hex_5f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_RationalHermitianCountable_CountableRatHerm
import Definitions.hex_24.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPlacesOfHasRealPar
import Definitions.hex_28.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PosDefFactor
import Definitions.hex_f7.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ImportsBisAlt
import Definitions.hex_71.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatAtIsCO
import Definitions.hex_f9.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMapLatLocEqLatO
import Definitions.hex_8e.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EventuallyMulClosed
import Definitions.hex_a3.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalHaarLatticeUnipotentIntegralStatement
import Definitions.hex_5e.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAddHaarTens
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
namespace GlobalTheory.CompanionTheory.MM
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.IwaAd PositivityTheory.PfSWUS GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.CompanionTheory.SwUnf GlobalTheory.CompanionTheory.HermPoisson GlobalTheory.CompanionTheory.SiegelUnip
variable {D : D7} {n : ℕ}
end GlobalTheory.CompanionTheory.MM


