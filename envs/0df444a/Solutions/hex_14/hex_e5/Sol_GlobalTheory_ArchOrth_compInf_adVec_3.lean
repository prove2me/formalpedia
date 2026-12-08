-- Prove2me | solution 3 for GlobalTheory.ArchOrth.compInf_adVec
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:35:07.412672+00:00
-- url     : https://prove2.me/submissions/b3d08970-dea6-4990-b0f0-45b94146c344

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_68.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittFrameFirstColumnsNeZero
import Definitions.hex_4c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormWittColumnTranslate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.ArchOrth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {n : ℕ} (w : InfinitePlace F) (z : Fin n → E) (i : Fin n) :
    compInf F E w (GlobalTheory.EisMidHt.adVec F z i) = inclR (F := F) w.Completion (z i) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold w.Completion; first | rfl | omega | ring | norm_num | simp_all | grind)
