-- Prove2me | Definitions.hex_46.hex_d7.Def_Development_AutomorphicArithmetic_CMTraceEmbeddings_CmFieldHermitianFormBaseChangeRealEqSum
-- name    : Development_AutomorphicArithmetic_CMTraceEmbeddings_CmFieldHermitianFormBaseChangeRealEqSum
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:35:26.732959+00:00
-- url     : https://prove2.me/theorems/46d7ceec-1089-558b-94b8-245b9381cc6b
-- title:
--   Cm Field Hermitian Form Base Change Real Eq Sum
-- statement:
--   Definitions and structural lemmas for Cm Field Hermitian Form Base Change Real Eq Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CMTraceEmbeddings/CmFieldHermitianFormBaseChangeRealEqSum.lean

import Mathlib
import Definitions.hex_f0.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_OrientEv
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.UPel.HT GlobalTheory.UPel.HT.Gen GlobalTheory.LKTrip GlobalTheory.LKGeo UpperTheory.Gal.W2.Seed UpperTheory.Gal.W2.Seed.Ori
open scoped TensorProduct
noncomputable def R {K : Type} [Fintype K] (c u v : K → ℂ) : ℝ :=
  ∑ k, 2 * (c k * u k * (starRingEnd ℂ) (v k)).re


