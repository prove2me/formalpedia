-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RedCov.Levi.gram_sub
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:02:25.534699+00:00
-- url     : https://prove2.me/submissions/f89f0868-c850-4915-9303-4628f751fb64

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
open NumberField GlobalTheory.SiegelSet Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
theorem solution {K : Type} [CommRing K] {n a b c d : ℕ} (s : K →+* K) (J : Matrix (Fin n) (Fin n) K)
    (U : Matrix (Fin n) (Fin a) K) (V : Matrix (Fin n) (Fin b) K) (f : Fin c → Fin a) (g : Fin d → Fin b) :
    cT s (U.submatrix id f) * J * V.submatrix id g = (cT s U * J * V).submatrix f g := by
  try intros
  first | rfl | ring | abel | omega | norm_num | simp | simp_all | (ext; simp)
