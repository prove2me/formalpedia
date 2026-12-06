-- Prove2me | Definitions.hex_23.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompIsotropicVector
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaDecompIsotropicVector
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:43:05.936776+00:00
-- url     : https://prove2.me/theorems/23c55a33-47d8-5b52-9393-8e72aa697ce9
-- title:
--   Iwasawa Decomp Isotropic Vector
-- statement:
--   Definitions and structural lemmas for Iwasawa Decomp Isotropic Vector, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaDecompIsotropicVector.lean

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_80.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLeviIdeleHomExists
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_78.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalCompactOneParameterLinesOfLieLines
import Definitions.hex_49.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanAdeleCMPrescribedEmbeddingValue
import Definitions.hex_12.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanCompatibleTransitive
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
open scoped TensorProduct NNReal Matrix
noncomputable section
namespace GlobalTheory.IwaAdelicIso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (F E) in

def infIdeal : Ideal (AE F E) where
  carrier := {z | At (evI F) z}
  zero_mem' := fun u _ => smul_zero u
  add_mem' := fun ha hb u hu => by rw [smul_add, ha u hu, hb u hu, add_zero]
  smul_mem' := fun c z hz u hu => by
    show u • (c • z) = 0
    rw [smul_eq_mul, ← mul_smul_comm, hz u hu, mul_zero]
end GlobalTheory.IwaAdelicIso
namespace GlobalTheory.IwaAdelicIso
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.IwaAdelicIso


