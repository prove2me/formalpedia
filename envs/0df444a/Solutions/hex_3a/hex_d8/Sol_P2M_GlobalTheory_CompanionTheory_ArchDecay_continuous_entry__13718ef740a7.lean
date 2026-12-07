-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_ArchDecay_continuous_entry__13718ef740a7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:46:12.206328+00:00
-- url     : https://prove2.me/submissions/e728fea7-7ab9-4891-a4a6-97818e8776bd

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_45.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealThetaKernelFormulaStatement
import Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
import Definitions.hex_e6.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilActionLocalBoundContinuous

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArchDecay
namespace GlobalTheory.CompanionTheory.ArchDecay
theorem _root_.solution (i j : Fin 2) : Continuous fun g : GL (Fin 2) ℝ => g.val i j :=
  Units.continuous_val.matrix_elem i j
end GlobalTheory.CompanionTheory.ArchDecay
