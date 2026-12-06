-- Prove2me | Definitions.hex_28.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulVecMulVecMulVec
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulVecMulVecMulVec
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T02:45:01.336551+00:00
-- url     : https://prove2.me/theorems/280a0c3b-4b88-53b2-92ef-056e0e31905c
-- title:
--   Smul Vec Mul Vec Mul Vec
-- statement:
--   Definitions and structural lemmas for Smul Vec Mul Vec Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmulVecMulVecMulVec.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_1c.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocUnifSum
import Definitions.hex_44.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RatStab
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
noncomputable section
namespace GlobalTheory.RatLeviPlane
variable {F E : Type} [Field F] [Field E] [Algebra F E]
def leviAB (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (x y : Fin n → E) (a b : E) :
    Matrix (Fin n) (Fin n) E :=
  1 + (a - 1) • Matrix.vecMulVec x (J *ᵥ fun i => σ (y i)) + (b - 1) • Matrix.vecMulVec y (J *ᵥ fun i => σ (x i))
section Form
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
variable {x y : Fin n → E}
end Form
end GlobalTheory.RatLeviPlane
namespace GlobalTheory.RatLeviPlane
end GlobalTheory.RatLeviPlane


