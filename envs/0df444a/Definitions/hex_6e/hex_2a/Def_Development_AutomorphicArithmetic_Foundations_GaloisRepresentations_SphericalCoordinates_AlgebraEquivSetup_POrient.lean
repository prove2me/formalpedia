-- Prove2me | Definitions.hex_6e.hex_2a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_POrient
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_POrient
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T10:00:55.033928+00:00
-- url     : https://prove2.me/theorems/6e2a87d3-7930-5397-86b4-193e51e19139
-- title:
--   POrient
-- statement:
--   Definitions and structural lemmas for POrient, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/AlgebraEquivSetup/POrient.lean

import Mathlib
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_OrientEv
import Definitions.hex_92.hex_d8.Def_Development_AutomorphicArithmetic_CMTraceEmbeddings_CmFieldRealTensorMatrixBijectiveCmType
import Definitions.hex_bc.hex_be.Def_Development_AutomorphicArithmetic_CMTraceEmbeddings_CmTypeTraceEmbeddingInjectiveOfLinearEquiv
import Definitions.hex_46.hex_d7.Def_Development_AutomorphicArithmetic_CMTraceEmbeddings_CmFieldHermitianFormBaseChangeRealEqSum
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.W2.Seed
open scoped TensorProduct
namespace UpperTheory.Gal.W2.Seed.Ori
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
def dv (A : Arith E) (n : ℕ) (σ : E →+* ℂ) (i : Fin n) : ℂ :=
  if 0 < (σ (A.hd n i : E)).re then Complex.I else -Complex.I
end UpperTheory.Gal.W2.Seed.Ori


