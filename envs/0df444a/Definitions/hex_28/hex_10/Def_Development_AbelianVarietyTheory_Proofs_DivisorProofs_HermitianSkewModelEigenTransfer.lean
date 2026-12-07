-- Prove2me | Definitions.hex_28.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewModelEigenTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSkewModelEigenTransfer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:49:22.070485+00:00
-- url     : https://prove2.me/theorems/2810c27e-bd94-5bc8-866a-7d378fdd222f
-- title:
--   Hermitian Skew Model Eigen Transfer
-- statement:
--   Definitions and structural lemmas for Hermitian Skew Model Eigen Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianSkewModelEigenTransfer.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_69.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapExistsScalarFactorAltBis
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzMapBarrelledSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
namespace GlobalTheory.XiTermDecayUnif
end GlobalTheory.XiTermDecayUnif
end


