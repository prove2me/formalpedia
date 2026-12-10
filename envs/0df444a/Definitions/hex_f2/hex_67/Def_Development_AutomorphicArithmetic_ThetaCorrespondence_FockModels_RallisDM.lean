-- Prove2me | Definitions.hex_f2.hex_67.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_RallisDM
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_RallisDM
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-10T05:12:55.109801+00:00
-- url     : https://prove2.me/theorems/f2679d37-634b-5d1a-8767-454e341fc445
-- title:
--   Rallis DM
-- statement:
--   Definitions and structural lemmas for Rallis DM, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RallisDM.lean

import Definitions.hex_9b.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RallisInnerProduct_GraphRelationExtendsFromFockVectorsToKFinite
import Definitions.hex_93.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinResidues_AnisotropicGlobalForms_DmOfHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
section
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
open GlobalTheory.Cusp
noncomputable section
namespace UpperTheory.Lit.Rallis.RallisIPProof
open GlobalTheory
end UpperTheory.Lit.Rallis.RallisIPProof
end
end


