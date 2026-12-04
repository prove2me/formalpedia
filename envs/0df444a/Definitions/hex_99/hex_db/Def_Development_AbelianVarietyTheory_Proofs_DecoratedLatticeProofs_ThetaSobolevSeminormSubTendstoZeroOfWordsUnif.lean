-- Prove2me | Definitions.hex_99.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaSobolevSeminormSubTendstoZeroOfWordsUnif
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaSobolevSeminormSubTendstoZeroOfWordsUnif
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T18:40:08.99562+00:00
-- url     : https://prove2.me/theorems/99dbfb5d-4174-5785-908e-83aa77f4f911
-- title:
--   Theta Sobolev Seminorm Sub Tendsto Zero Of Words Unif
-- statement:
--   Definitions and structural lemmas for Theta Sobolev Seminorm Sub Tendsto Zero Of Words Unif, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ThetaSobolevSeminormSubTendstoZeroOfWordsUnif.lean

import Mathlib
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
namespace GlobalTheory.ThetaDens
end GlobalTheory.ThetaDens


