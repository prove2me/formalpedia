-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellTop.mix_solve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:52:12.880265+00:00
-- url     : https://prove2.me/submissions/5d0f438e-5952-4193-b0d3-d4e7c203d6dc

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_64.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvFinSSOneNot
import Definitions.hex_75.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfComps
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
import Theorems.hex_a5.hex_ac.Thm_GlobalTheory_CompanionTheory_CellTop_det_mix_one
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open scoped Matrix
variable {R n : Type*} [CommRing R] [Fintype n] [DecidableEq n]
namespace GlobalTheory.CompanionTheory.CellTop
theorem _root_.solution {e : R} (hee : e * e = e) {C d x : Matrix n n R} (hu : IsUnit (1 - e + e * C.det))
    (hx : e • x = x) (hB : C * x = e • d) :
    Ring.inverse (1 - e + e * C.det) • (((1 - e) • (1 : Matrix n n R) + e • C).adjugate * (e • d)) = x := by
  have h1 : ((1 - e) • (1 : Matrix n n R) + e • C) * x = e • d := by
    rw [add_mul, smul_mul_assoc, one_mul, smul_mul_assoc, hB, smul_smul, hee, sub_smul, one_smul, hx, sub_self,
      zero_add]
  rw [← h1, ← mul_assoc, Matrix.adjugate_mul, det_mix_one hee, smul_mul_assoc, one_mul, smul_smul,
    Ring.inverse_mul_cancel _ hu, one_smul]
end GlobalTheory.CompanionTheory.CellTop
