-- Prove2me | Definitions.hex_8f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledTensorLatticeLeCompletedHomLatticeOffPlace
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ScaledTensorLatticeLeCompletedHomLatticeOffPlace
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:49:44.79201+00:00
-- url     : https://prove2.me/theorems/8f9b7f56-fbfe-5e8a-99e3-baeb466d5bb7
-- title:
--   Scaled Tensor Lattice Le Completed Hom Lattice Off Place
-- statement:
--   Definitions and structural lemmas for Scaled Tensor Lattice Le Completed Hom Lattice Off Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ScaledTensorLatticeLeCompletedHomLatticeOffPlace.lean

import Mathlib
import Definitions.hex_5c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RedMFrMapAdjZero
import Definitions.hex_14.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LatOEqHatA
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Definitions.hex_3b.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNsmulIntMemLatO
import Definitions.hex_26.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdeleTensorComponentIdempotentSumAddConjEqOne
import Definitions.hex_39.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceIdempotentUnderEqOfLiesOver
import Definitions.hex_48.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_MemLatOIffExistsActO
import Definitions.hex_1c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumAddConjIdempotentConjFixed
import Definitions.hex_b8.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeStrongApproxOpenCompact
import Definitions.hex_3d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFiniteAdeleOfSplitPlacesIdempotentSumStatement
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCompletedMatrixGroupOfLocalMultiplierStatement
import Definitions.hex_80.hex_12.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplierStandardLatticeOfMoverTrivialStatement
import Definitions.hex_2f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsMultiplierShiftedLatticeAwayFromPlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Ker GlobalTheory.AdSpan
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.LiftLevel.TrOff
section Help
variable {D : D7} {S T : HSp D}
noncomputable def gm (S T : HSp D) (γ : Af D.host.F) (y : Matrix (Fin S.rank) (Fin T.rank) D.host.E) : WO S T :=
  Matrix.of fun a k => (pairA D.host.F 0 γ) ⊗ₜ[D.host.F] y k a
end Help
end GlobalTheory.LiftLevel.TrOff
namespace GlobalTheory.LiftLevel
end GlobalTheory.LiftLevel
end


