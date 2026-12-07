-- Prove2me | Definitions.hex_4c.hex_47.Def_Development_AutomorphicArithmetic_DivisorFrames_UnipotentRationalHeightBound
-- name    : Development_AutomorphicArithmetic_DivisorFrames_UnipotentRationalHeightBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T13:52:57.038106+00:00
-- url     : https://prove2.me/theorems/4c47d513-bc88-5a01-86dc-e7ca518058ea
-- title:
--   Unipotent Rational Height Bound
-- statement:
--   Definitions and structural lemmas for Unipotent Rational Height Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/UnipotentRationalHeightBound.lean

import Mathlib
import Definitions.hex_9b.hex_b1.Def_Development_AutomorphicArithmetic_DivisorFrames_CompactAdeleNormBounded
import Definitions.hex_1f.hex_3b.Def_Development_AutomorphicArithmetic_DivisorFrames_SkewUnitaryReductionTheory
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_17.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTorusUOne
import Definitions.hex_e9.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalLeviClosureMem
import Definitions.hex_6a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationUnramifiedIdentity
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
open GlobalTheory.ConeSmallUnf
section
open GlobalTheory.LeviDecomp GlobalTheory.StabCosetDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end


