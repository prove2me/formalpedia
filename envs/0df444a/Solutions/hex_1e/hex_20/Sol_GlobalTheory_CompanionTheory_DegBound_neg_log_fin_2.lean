-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DegBound.neg_log_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:15:19.014805+00:00
-- url     : https://prove2.me/submissions/fc712bb7-1634-45a6-a6b8-7d934e2673ce

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_5a.hex_3f.Thm_GlobalTheory_CompanionTheory_DegBound_one_le_fin
import Theorems.hex_38.hex_b9.Thm_GlobalTheory_CompanionTheory_DegBound_sz_nonneg
import Theorems.hex_89.hex_dc.Thm_GlobalTheory_CompanionTheory_DegBound_nF_nonneg
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_CompanionTheory_DegBound_sz_rows_le
import Theorems.hex_4d.hex_cc.Thm_GlobalTheory_CompanionTheory_DegBound_neg_log_le
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
namespace GlobalTheory.CompanionTheory.DegBound
theorem _root_.solution (hF : MulF) (x : GA E n) (w : HeightOneSpectrum (𝓞 E)) (A : Matrix (Fin n) (Fin k) (Ad E))
    (s : Fin k → Fin n) (hY : x.val.submatrix s id * A = 1) (hk : k ≤ n) :
    -Real.log (nF (A.map (cW w))) ≤ n * Real.posLog (sz (x.val.map (cW w))) := by
  have h1 : (x.val.map (cW w)).submatrix s id * A.map (cW w) = 1 := by
    have h : ((x.val.submatrix s id) * A).map (cW w) = (1 : Matrix (Fin k) (Fin k) (Ad E)).map (cW w) := by rw [hY]
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have h2 := one_le_fin hF _ _ h1
  have h3 : sz ((x.val.map (cW w)).submatrix s id) ^ k ≤ sz (x.val.map (cW w)) ^ k :=
    pow_le_pow_left₀ (sz_nonneg _) (sz_rows_le _ s) k
  have h4 : 1 ≤ sz (x.val.map (cW w)) ^ k * nF (A.map (cW w)) :=
    h2.trans (mul_le_mul_of_nonneg_right h3 (nF_nonneg _))
  refine (neg_log_le (sz_nonneg _) (nF_nonneg _) h4).trans ?_
  have : (k : ℝ) ≤ n := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_right this Real.posLog_nonneg
end GlobalTheory.CompanionTheory.DegBound
