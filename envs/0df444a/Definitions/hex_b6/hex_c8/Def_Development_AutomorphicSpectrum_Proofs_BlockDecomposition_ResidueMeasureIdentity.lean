-- Prove2me | Definitions.hex_b6.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueMeasureIdentity
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueMeasureIdentity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T01:11:01.009274+00:00
-- url     : https://prove2.me/theorems/b6c8877b-e424-5e28-b51f-b8949bff10d4
-- title:
--   Residue Measure Identity
-- statement:
--   Definitions and structural lemmas for Residue Measure Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueMeasureIdentity.lean

import Definitions.hex_d1.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResABound
import Definitions.hex_54.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientSubStatement
import Definitions.hex_e5.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientUniformLimitStatement
import Definitions.hex_d2.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialCoefficientRankZeroStatement
import Definitions.hex_1e.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvarianceOfConstantFourierCoefficientStatement
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_e3.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_HermitianForms_ExistsIsCharAFOfStd
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOfMem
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
namespace GlobalTheory.CompanionTheory.ResMu
open Set GlobalTheory.Eis
variable {D : D7} {p : ℕ}
end GlobalTheory.CompanionTheory.ResMu


