-- Prove2me | Definitions.hex_d0.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdaptedPlaneRestriction
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:59:16.771271+00:00
-- url     : https://prove2.me/theorems/d080ea8c-3902-59c4-b2f0-302136d0e456
-- title:
--   Hermitian Adapted Plane Restriction
-- statement:
--   Definitions and structural lemmas for Hermitian Adapted Plane Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianAdaptedPlaneRestriction.lean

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
namespace GlobalTheory.LeviTorusH
open Matrix
variable {R : Type} [CommRing R] {n m : ℕ}
def torusMat (c : R →+* R) (J : Matrix (Fin n) (Fin n) R) (X Y : Fin n → R) (t : Rˣ) : Matrix (Fin n) (Fin n) R :=
  1 + ((t : R) - 1) • vecMulVec X (J *ᵥ fun i => c (Y i)) + (c (↑t⁻¹ : R) - 1) • vecMulVec Y (J *ᵥ fun i => c (X i))
section
variable (c : R →+* R) (J : Matrix (Fin n) (Fin n) R) (X Y : Fin n → R)
end
section Props
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R} {X Y : Fin n → R}
  (hc : ∀ r, c (c r) = r) (hJ : ∀ i j, c (J j i) = J i j)
  (hXY : X ⬝ᵥ J *ᵥ (fun i => c (Y i)) = 1)
include hc hJ hXY
end Props
end GlobalTheory.LeviTorusH
namespace GlobalTheory.LeviTorusH
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.LeviTorusH


