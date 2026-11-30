-- Prove2me | Definitions.hex_45.hex_86.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsOfTensorFourthPower
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsOfTensorFourthPower
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T13:20:00.62121+00:00
-- url     : https://prove2.me/theorems/45868ff7-959a-535a-937d-d8f70b8085ed
-- title:
--   Lattice Jets Are Bounded Moments Of Tensor Fourth Power
-- statement:
--   Definitions and structural lemmas for Lattice Jets Are Bounded Moments Of Tensor Fourth Power, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LatticeJetsAreBoundedMomentsOfTensorFourthPower.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5a.hex_21.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_IsSemiChar
import Definitions.hex_9f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerCoefficientNormLeOneIffJetsBoundedMeasureMStatement
import Definitions.hex_e0.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMulStatement
import Definitions.hex_2c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientOfFamilyZeroOffEmbeddingStatement
import Definitions.hex_f5.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMulOfDisjointSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomN Formalism.L2.Th1.H
noncomputable section
namespace GlobalTheory.MomRoot
variable {n : Type} [Fintype n]
def sliceL (a : Fin 4) : (Fin 4 × n → ℂ) →L[ℂ] (n → ℂ) :=
  ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (a, i)
def fourBlockInclusionVector (b : Fin 4) (x : n → ℂ) : Fin 4 × n → ℂ := fun z => if z.1 = b then x z.2 else 0
end GlobalTheory.MomRoot
namespace GlobalTheory.MomRoot
end GlobalTheory.MomRoot


