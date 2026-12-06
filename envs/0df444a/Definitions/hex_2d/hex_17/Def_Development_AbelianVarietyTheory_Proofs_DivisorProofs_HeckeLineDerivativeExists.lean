-- Prove2me | Definitions.hex_2d.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineDerivativeExists
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLineDerivativeExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T04:55:34.889294+00:00
-- url     : https://prove2.me/theorems/2d17a56f-de2b-5186-8a4d-7c6bbbffc154
-- title:
--   Hecke Line Derivative Exists
-- statement:
--   Definitions and structural lemmas for Hecke Line Derivative Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeLineDerivativeExists.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_d4.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParaSpan
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.LeviLineChar
end GlobalTheory.LeviLineChar
noncomputable section
namespace GlobalTheory.LeviLineChar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {d d₁ : ℕ}
end GlobalTheory.LeviLineChar
noncomputable section
namespace GlobalTheory.LeviLineChar
end GlobalTheory.LeviLineChar


