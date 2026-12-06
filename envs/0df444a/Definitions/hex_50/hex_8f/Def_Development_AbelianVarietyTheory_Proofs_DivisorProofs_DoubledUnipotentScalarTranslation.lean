-- Prove2me | Definitions.hex_50.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnipotentScalarTranslation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnipotentScalarTranslation
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T22:58:15.531484+00:00
-- url     : https://prove2.me/theorems/508f6db8-8e7f-5046-8c5a-0e1a94e5227f
-- title:
--   Doubled Unipotent Scalar Translation
-- statement:
--   Definitions and structural lemmas for Doubled Unipotent Scalar Translation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledUnipotentScalarTranslation.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4d.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipMat
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.DblUnipU
open Matrix GlobalTheory.DblUnip GlobalTheory.LeviTorus
variable {R : Type} [CommRing R] {d : ℕ}
section Props
variable {c : R →+* R} {J : Matrix (Fin d) (Fin d) R} {X Y : Fin d → R}
  (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = -J i j)
  (hXX : X ⬝ᵥ J *ᵥ (fun i => c (X i)) = 0) (hYY : Y ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 0)
end Props
end GlobalTheory.DblUnipU


