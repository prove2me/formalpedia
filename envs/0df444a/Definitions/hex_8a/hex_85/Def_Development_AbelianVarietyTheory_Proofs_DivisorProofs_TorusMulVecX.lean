-- Prove2me | Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusMulVecX
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T21:02:31.450307+00:00
-- url     : https://prove2.me/theorems/8a8521a0-66f9-544c-97ba-142ad055583c
-- title:
--   Torus Mul Vec X
-- statement:
--   Definitions and structural lemmas for Torus Mul Vec X, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TorusMulVecX.lean

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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
namespace GlobalTheory.LeviTorus
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}
def torusMat (c : R →+* R) (J : Matrix (Fin n) (Fin n) R) (X Y : Fin n → R) (t : Rˣ) : Matrix (Fin n) (Fin n) R :=
  1 + ((t : R) - 1) • vecMulVec X (J *ᵥ fun i => c (Y i)) + (1 - c (↑t⁻¹ : R)) • vecMulVec Y (J *ᵥ fun i => c (X i))
section
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R) (X Y : Fin n → R)
end
section Props
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {X Y : Fin n → R}
  (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = -J i j)
  (hXX : X ⬝ᵥ J *ᵥ (fun i => c (X i)) = 0) (hYY : Y ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 0)
  (hXY : X ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 1)
include hc hJ hXY
end Props
end GlobalTheory.LeviTorus
namespace GlobalTheory.LeviTorus
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LeviTorus


