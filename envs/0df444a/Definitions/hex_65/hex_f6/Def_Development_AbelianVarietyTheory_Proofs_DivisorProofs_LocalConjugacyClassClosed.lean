-- Prove2me | Definitions.hex_65.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugacyClassClosed
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugacyClassClosed
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:49.70651+00:00
-- url     : https://prove2.me/theorems/65f636ee-6bf7-5864-b6c4-1ae20f7aa31d
-- title:
--   Local Conjugacy Class Closed
-- statement:
--   Definitions and structural lemmas for Local Conjugacy Class Closed, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugacyClassClosed.lean

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_11.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyEqOfAevalOfLinearIndependent
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
import Definitions.hex_32.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRatAlgebraDecompFactorwise
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
namespace GlobalTheory.ClosedClass
section Alg
variable (S F B : Type) [Field S] [Algebra ℚ S] [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [Ring B]
  [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] [FiniteDimensional F B]
noncomputable abbrev cen : S ⊗[ℚ] F →ₐ[S] S ⊗[ℚ] B :=
  Algebra.TensorProduct.map (AlgHom.id S S) (IsScalarTower.toAlgHom ℚ F B)
end Alg
end GlobalTheory.ClosedClass
namespace GlobalTheory.ClosedClass
section Conj
variable (S F B : Type) [Field S] [Algebra ℚ S] [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [Ring B]
  [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] [FiniteDimensional F B]
noncomputable abbrev trL : S ⊗[ℚ] B →ₗ[S] S :=
  (LinearMap.trace S (S ⊗[ℚ] B)).comp (Algebra.lmul S (S ⊗[ℚ] B)).toLinearMap
end Conj
end GlobalTheory.ClosedClass
namespace GlobalTheory.ClosedClass
section Top
variable (S F B : Type) [Field S] [Algebra ℚ S] [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [Ring B]
  [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] [FiniteDimensional F B]
end Top
end GlobalTheory.ClosedClass
open Matrix NumberField IsDedekindDomain GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.OrbFinAf
open scoped TensorProduct Classical
namespace GlobalTheory.OrbFinAf
end GlobalTheory.OrbFinAf


