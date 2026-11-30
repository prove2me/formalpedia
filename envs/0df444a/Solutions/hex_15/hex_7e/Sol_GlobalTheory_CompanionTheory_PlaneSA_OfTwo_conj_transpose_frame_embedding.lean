-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PlaneSA.OfTwo.conj_transpose_frame_embedding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:58:30.375607+00:00
-- url     : https://prove2.me/submissions/5512549e-28ab-4b3f-b486-0ed9c0d0260f

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_7f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeFrameEmbedding
import Theorems.hex_2f.hex_21.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_cT_add
import Theorems.hex_ff.hex_41.Thm_GlobalTheory_CompanionTheory_PlaneSA_OfTwo_cT_sub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.UG Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.OfTwo
variable {S : Type} [CommRing S] {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
namespace GlobalTheory.CompanionTheory.PlaneSA.OfTwo
theorem _root_.solution (c : S →+* S) (V : Matrix m n S) (P : Matrix n m S) (x : Matrix n n S) :
    cT c (emb0 V P x) = 1 + cT c P * (cT c x - 1) * cT c V := by
  rw [emb0, cT_add, cT_one, cT_mul, cT_mul, cT_sub, cT_one, Matrix.mul_assoc]
end GlobalTheory.CompanionTheory.PlaneSA.OfTwo
