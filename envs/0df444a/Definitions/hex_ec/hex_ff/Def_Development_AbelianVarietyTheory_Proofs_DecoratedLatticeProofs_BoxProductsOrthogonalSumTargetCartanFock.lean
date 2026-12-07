-- Prove2me | Definitions.hex_ec.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoxProductsOrthogonalSumTargetCartanFock
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BoxProductsOrthogonalSumTargetCartanFock
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-07T21:20:16.949482+00:00
-- url     : https://prove2.me/theorems/ecff080c-8fd1-5506-b9ee-a9ca102cb2aa
-- title:
--   Box Products Orthogonal Sum Target Cartan Fock
-- statement:
--   Definitions and structural lemmas for Box Products Orthogonal Sum Target Cartan Fock, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/BoxProductsOrthogonalSumTargetCartanFock.lean

import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_35.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SumMatApply
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsCartanInvolutionOrthDecBlockSumRealMatStatement
import Definitions.hex_2e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OrthDecSumLatticeSelfDualStatement
import Definitions.hex_71.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPolynomialFockThetaVectorOrthogonalBoxProductStatement
import Definitions.hex_96.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SphericalOutsideBoxProductOrthDecSumLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
open GlobalTheory.Core.Rk.SumBox
noncomputable section
namespace GlobalTheory.Core.Rk.SumBox
end GlobalTheory.Core.Rk.SumBox
end


