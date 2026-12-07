-- Prove2me | Definitions.hex_d5.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentHaarModulus
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviUnipotentHaarModulus
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T18:05:12.550489+00:00
-- url     : https://prove2.me/theorems/d5eb88cc-8b05-5592-9e66-2345e22be80e
-- title:
--   Levi Unipotent Haar Modulus
-- statement:
--   Definitions and structural lemmas for Levi Unipotent Haar Modulus, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeviUnipotentHaarModulus.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_dc.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatHomOfGAdSymm
import Definitions.hex_9d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedNonzero
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_3b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureProductGroupsStatement
import Definitions.hex_46.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalHomeomorphHeisenbergStatement
import Definitions.hex_6c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarScalingLinearEquivUnitStatement
import Definitions.hex_1a.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarCharMulConjEqAbsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LeviModulus
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.LeviModulus
end


