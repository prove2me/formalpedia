-- Prove2me | solution 1 for GlobalTheory.DblVacFlip.flipPt_mem_KD
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:19:30.64713+00:00
-- url     : https://prove2.me/submissions/01bf9f9d-17f6-4247-8e41-5681d1096d2d

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_d7.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagOneNegOneConjAntidiagonalStabilizerMem
import Theorems.hex_80.hex_fa.Thm_GlobalTheory_DblVacFlip_matD_flipPt
import Theorems.hex_52.hex_42.Thm_GlobalTheory_DblVacFlip_flipAt_mulVec_mem_latD
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacFlip
open GlobalTheory.DblVac
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B
namespace GlobalTheory.DblVacFlip
theorem _root_.solution (σ : E →ₐ[F] E) {d : ℕ} (W : Spc F E d) (v : Pl F) : flipPt σ W v ∈ KD σ W v := by
  refine ⟨fun x hx => ?_, fun z hz => ⟨flipAt_mulVec_mem_latD v W hz, flipAt_mulVec_mem_latD v W hz⟩⟩
  have e1 : matD (flipPt σ W v) - 1 = (GlobalTheory.LatVac.liftV v 1 : AF F) • (flipM d - 1) := by
    rw [matD_flipPt, flipAt, smul_sub, sub_smul, one_smul]; abel
  rw [e1, smul_smul, mul_idem_eq_zero v hx, zero_smul]
end GlobalTheory.DblVacFlip
