-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RswNoFrame.st_gram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T17:09:09.883871+00:00
-- url     : https://prove2.me/submissions/3f44475b-7989-495c-85ff-1aeaf704dae6

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_56.hex_ec.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_HermitianHassePrincipleHolds
import Definitions.hex_6f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_HermitianTraceForms_ExistsGlIsometryCompEqOfNondegenerate
import Definitions.hex_d4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CongrOverOfFrame
import Theorems.hex_5a.hex_27.Thm_GlobalTheory_CompanionTheory_RswNoFrame_st_mul
import Theorems.hex_f3.hex_f1.Thm_GlobalTheory_CompanionTheory_RswNoFrame_st_st

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RswNoFrame
variable {R : Type*} [CommRing R] (c : R →+* R)
variable {c}
namespace GlobalTheory.CompanionTheory.RswNoFrame
theorem _root_.solution (hc : ∀ x, c (c x) = x) {N m n : Type*} [Fintype N] {G : Matrix N N R} (hG : st c G = G)
    (A : Matrix N m R) (B : Matrix N n R) : st c (st c A * G * B) = st c B * G * A := by
  rw [st_mul, st_mul, st_st hc, hG, Matrix.mul_assoc]
end GlobalTheory.CompanionTheory.RswNoFrame
