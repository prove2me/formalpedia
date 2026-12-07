-- Prove2me | Definitions.hex_df.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionLocallyConstant
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldWeilActionLocallyConstant
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:33:15.208304+00:00
-- url     : https://prove2.me/theorems/df902236-1ed2-516c-adfe-abea4767bab4
-- title:
--   Field Weil Action Locally Constant
-- statement:
--   Definitions and structural lemmas for Field Weil Action Locally Constant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldWeilActionLocallyConstant.lean

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_5b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NsgDivNorm
import Definitions.hex_47.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesisStatement
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Definitions.hex_2d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesis
import Definitions.hex_74.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilSmoothnessHypothesis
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
open scoped Topology
open Filter Matrix Ad3.K.GL2LocalData GlobalTheory.CompanionTheory.WeilSmooth GlobalTheory.CompanionTheory.WeilPiRep
noncomputable section
namespace GlobalTheory.CompanionTheory.WeilLocConst
end GlobalTheory.CompanionTheory.WeilLocConst


