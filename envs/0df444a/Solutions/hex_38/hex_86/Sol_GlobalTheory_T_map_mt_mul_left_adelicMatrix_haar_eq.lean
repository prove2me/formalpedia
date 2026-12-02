-- Prove2me | solution 1 for GlobalTheory.T.map_mt_mul_left_adelicMatrix_haar_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:59:27.691308+00:00
-- url     : https://prove2.me/submissions/65dc987f-1853-4a5a-95bd-7428cd5262fd

import Mathlib
import Definitions.hex_25.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMtMulLeftAdelicMatrixHaarEq
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_54.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MapMtMulLeftAdelicMatrixHaarEqStatement
import Theorems.hex_1f.hex_89.Thm_GlobalTheory_map_mt_mul_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (V : HSp D) (m : ℕ) (g : GA D V) (μ : Measure (Mx D V.rank m)), μ.IsAddHaarMeasure → μ.map (fun x : Mx D V.rank m => (HMul.hMul (mt V g) (x : Matrix (Fin V.rank) (Fin m) (AE D)) : Mx D V.rank m)) = μ := by
  first | exact @GlobalTheory.map_mt_mul_eq | exact GlobalTheory.map_mt_mul_eq | (intros; apply GlobalTheory.map_mt_mul_eq <;> assumption)
end _root_.GlobalTheory.T
