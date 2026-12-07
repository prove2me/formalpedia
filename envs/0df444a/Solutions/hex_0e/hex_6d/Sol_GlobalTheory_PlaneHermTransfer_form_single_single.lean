-- Prove2me | solution 1 for GlobalTheory.PlaneHermTransfer.form_single_single
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:40:26.999589+00:00
-- url     : https://prove2.me/submissions/d214ba56-c591-4361-bd92-d60142a7aef4

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_4a.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormSingleSingle
import Theorems.hex_b0.hex_2f.Thm_GlobalTheory_PlaneHermTransfer_form_single
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
open GlobalTheory GlobalTheory.PlaneHermTransfer
variable {F E : Type} [Field F] [Field E] [Algebra F E]
theorem solution (σ : E →ₐ[F] E) {m : ℕ} (J : Matrix (Fin m) (Fin m) E)
    (j k : Fin m) : form σ J (Pi.single j 1) (Pi.single k 1) = J j k := by
  rw [form_single]; simp
