-- Prove2me | Definitions.hex_ee.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiExpansionBounded
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierJacobiExpansionBounded
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T18:57:15.826264+00:00
-- url     : https://prove2.me/theorems/ee38b68f-4ea4-58b1-aba4-cafc88e97fc2
-- title:
--   Fourier Jacobi Expansion Bounded
-- statement:
--   Definitions and structural lemmas for Fourier Jacobi Expansion Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FourierJacobiExpansionBounded.lean

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_54.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftEisensteinLevelSubgroup
import Definitions.hex_d7.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TsumMeas
import Definitions.hex_eb.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StronglyMeasurableTwistedLatticeSumStatement
import Definitions.hex_a4.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeisenbergCharacterBilinearLawsStatement
import Definitions.hex_09.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralEqFundamentalDomainLatticeSumStatement
import Definitions.hex_d6.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientHeisenbergExpansionStatement
import Definitions.hex_05.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShAdd
import Definitions.hex_1e.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SchwartzLatticeSumBoundedAltBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.CompanionTheory.FJE
end GlobalTheory.CompanionTheory.FJE


