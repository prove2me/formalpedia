-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.DegBound.neg_log_inf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:25:03.16332+00:00
-- url     : https://prove2.me/submissions/869752b2-22fe-47d5-b713-a5f712bde895

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_fe.hex_b4.Thm_GlobalTheory_CompanionTheory_DegBound_one_le_inf
import Theorems.hex_38.hex_b9.Thm_GlobalTheory_CompanionTheory_DegBound_sz_nonneg
import Theorems.hex_5e.hex_35.Thm_GlobalTheory_CompanionTheory_DegBound_sz_rows_le
import Theorems.hex_49.hex_16.Thm_GlobalTheory_CompanionTheory_DegBound_sz_sq_le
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
theorem _root_.solution (hI : MulI) (hW : WedgeI) (x : GA E n) (v : InfinitePlace E) (A : Matrix (Fin n) (Fin k) (Ad E))
    (s : Fin k → Fin n) (hY : x.val.submatrix s id * A = 1) (hk : k ≤ n) :
    -Real.log (nI (A.map (cV v))) ≤
      n * (Real.posLog ((n : ℝ) * n) + Real.posLog (⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2)) := by
  have h1 : (x.val.map (cV v)).submatrix s id * A.map (cV v) = 1 := by
    have h : ((x.val.submatrix s id) * A).map (cV v) = (1 : Matrix (Fin k) (Fin k) (Ad E)).map (cV v) := by rw [hY]
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)] at h
    exact h
  have hkn : (k : ℝ) ≤ n := by exact_mod_cast hk
  have hT : 0 ≤ ⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2 := Real.iSup_nonneg fun _ => by positivity
  have h2 := one_le_inf hI _ _ h1
  have hN : 0 ≤ nI (A.map (cV v)) := (hW (Fin n)).nonneg (Fin k) (A.map (cV v))
  have h3 : sz ((x.val.map (cV v)).submatrix s id) ^ 2 ≤ ⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2 :=
    (pow_le_pow_left₀ (sz_nonneg _) (sz_rows_le _ s) 2).trans (sz_sq_le (x.val.map (cV v)))
  have h4 : 1 ≤ (((n : ℝ) * n) * ⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2) ^ k * nI (A.map (cV v)) := by
    refine h2.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ k) hN)
    exact mul_le_mul (by gcongr) h3 (by positivity) (by positivity)
  refine (neg_log_le (by positivity) hN h4).trans ?_
  have h5 : Real.posLog (((n : ℝ) * n) * ⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2) ≤ _ := Real.posLog_mul
  calc (k : ℝ) * Real.posLog (((n : ℝ) * n) * ⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2)
      ≤ n * Real.posLog (((n : ℝ) * n) * ⨆ p : Fin n × Fin n, ‖cV v (x.val p.1 p.2)‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hkn Real.posLog_nonneg
    _ ≤ _ := mul_le_mul_of_nonneg_left h5 (by positivity)
end GlobalTheory.CompanionTheory.DegBound
