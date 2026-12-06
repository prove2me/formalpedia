-- Prove2me | solution 1 for GlobalTheory.AdelicCoordF.smul_vec_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T05:43:47.242793+00:00
-- url     : https://prove2.me/submissions/932994c6-b023-46ed-ade0-453177fbb90e

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_2c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousKeepParts
import Definitions.hex_44.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLinearCoordinatesContinuousFiniteRealPoint
import Theorems.hex_e9.hex_2a.Thm_GlobalTheory_AdelicCoord_incF_sndA
import Theorems.hex_c3.hex_2e.Thm_GlobalTheory_AdelicCoord_incI_fstA
import Theorems.hex_53.hex_5f.Thm_GlobalTheory_AdelicCoord_pairA_mul_eq_zero_iff_fst
import Theorems.hex_c4.hex_77.Thm_GlobalTheory_AdelicCoord_pairA_mul_eq_zero_iff_snd
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.AdelicCoordF
open GlobalTheory.AdelicCoord (incF incI incF_sndA incI_fstA pairA_mul_eq_zero_iff_snd pairA_mul_eq_zero_iff_fst)
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdelicCoordF
theorem _root_.solution {N : ℕ} (u : Fin N → AF F) : pairA F 0 1 • u = 0 ↔ GlobalTheory.SWQ.fin u = 0 := by
  rw [funext_iff, funext_iff]
  exact forall_congr' fun l => pairA_mul_eq_zero_iff_snd F (u l)
end GlobalTheory.AdelicCoordF
