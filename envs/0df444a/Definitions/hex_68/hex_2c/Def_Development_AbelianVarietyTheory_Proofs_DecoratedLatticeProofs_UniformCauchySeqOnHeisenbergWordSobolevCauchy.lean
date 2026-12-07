-- Prove2me | Definitions.hex_68.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UniformCauchySeqOnHeisenbergWordSobolevCauchy
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UniformCauchySeqOnHeisenbergWordSobolevCauchy
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-07T21:54:53.131567+00:00
-- url     : https://prove2.me/theorems/682c5a3f-6033-53f3-9bc6-2e192403b778
-- title:
--   Uniform Cauchy Seq On Heisenberg Word Sobolev Cauchy
-- statement:
--   Definitions and structural lemmas for Uniform Cauchy Seq On Heisenberg Word Sobolev Cauchy, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/UniformCauchySeqOnHeisenbergWordSobolevCauchy.lean

import Mathlib
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSobolevBoundThetaPointwise
import Definitions.hex_6e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SobContId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal ENNReal TensorProduct Classical
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW GlobalTheory.RegSch
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (RealMat IsFockVec)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (swSec sZero IsKFinVec delta ThetaClause)
open GlobalTheory.Core.Rk.SW (sch)
open GlobalTheory.Mem.AutSpace (SmFun)
open GlobalTheory.Size (sobO thetaLevel)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.ThetaDens
noncomputable section
namespace GlobalTheory.ThetaDensCauchy
open GlobalTheory.Size
section
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D}
end
end GlobalTheory.ThetaDensCauchy


