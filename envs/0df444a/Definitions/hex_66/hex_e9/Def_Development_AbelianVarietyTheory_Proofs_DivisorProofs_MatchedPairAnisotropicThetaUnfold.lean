-- Prove2me | Definitions.hex_66.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaUnfold
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairAnisotropicThetaUnfold
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:52:52.347003+00:00
-- url     : https://prove2.me/theorems/66e9ff66-0891-55fe-959f-9cfc0f669b22
-- title:
--   Matched Pair Anisotropic Theta Unfold
-- statement:
--   Definitions and structural lemmas for Matched Pair Anisotropic Theta Unfold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedPairAnisotropicThetaUnfold.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableAtFoldrLineDer
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_52.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftBoundedDerivativesStatement
import Definitions.hex_b5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelModerateGrowthStatement
import Definitions.hex_3a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftRealLineDerivativeStatement
import Definitions.hex_2d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialThetaKernelSmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ContDiff
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
namespace GlobalTheory.ThK.GrowthDiff
open GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.RealLineGrowthDerivative
end GlobalTheory.ThK.GrowthDiff
end


