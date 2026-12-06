-- Prove2me | Definitions.hex_7a.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewAdaptedPlanePairOfPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T21:03:00.249615+00:00
-- url     : https://prove2.me/theorems/7a1a7859-56ad-5c37-97aa-f800707dbcb7
-- title:
--   Skew Adapted Plane Pair Of Pair
-- statement:
--   Definitions and structural lemmas for Skew Adapted Plane Pair Of Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewAdaptedPlanePairOfPair.lean

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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
namespace GlobalTheory.LeviTorusExists
open Matrix
section Gen
variable {R : Type} [CommRing R] {d : ℕ}
def sesq (c : R →+* R) (j : Matrix (Fin d) (Fin d) R) (u w : Fin d → R) : R := u ⬝ᵥ j *ᵥ fun i => c (w i)
def torusMat (c : R →+* R) (j : Matrix (Fin d) (Fin d) R) (x y : Fin d → R) (t s : R) : Matrix (Fin d) (Fin d) R :=
  1 + (t - 1) • vecMulVec x (j *ᵥ fun i => c (y i)) + (1 - s) • vecMulVec y (j *ᵥ fun i => c (x i))
variable {c : R →+* R} {j : Matrix (Fin d) (Fin d) R}
end Gen
section Spec
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end Spec
end GlobalTheory.LeviTorusExists


