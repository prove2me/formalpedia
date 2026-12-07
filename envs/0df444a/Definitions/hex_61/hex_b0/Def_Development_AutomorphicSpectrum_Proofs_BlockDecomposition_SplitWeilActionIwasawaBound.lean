-- Prove2me | Definitions.hex_61.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionIwasawaBound
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilActionIwasawaBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:31:34.851922+00:00
-- url     : https://prove2.me/theorems/61b06d84-65cc-5faf-aa31-0ff0d4f0f472
-- title:
--   Split Weil Action Iwasawa Bound
-- statement:
--   Definitions and structural lemmas for Split Weil Action Iwasawa Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SplitWeilActionIwasawaBound.lean

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_38.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedRepresentationHypothesis
import Definitions.hex_be.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitInducedMaxCompactVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2 lc)
open scoped NumberField.AdeleRing ValuativeRel
open Ad3.K.GL2LocalData
noncomputable section
namespace GlobalTheory.CompanionTheory.SplitPi.Iwasawa
open GlobalTheory.CompanionTheory.SplitRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
def rd (g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F :=
  !![g.val 0 0 / (g.val).det, g.val 0 1 / (g.val).det; g.val 1 0, g.val 1 1]
end GlobalTheory.CompanionTheory.SplitPi.Iwasawa


