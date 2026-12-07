-- Prove2me | solution 2 for GlobalTheory.LeviModulus.HCoord.hmat_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T14:09:58.517738+00:00
-- url     : https://prove2.me/submissions/a23d1569-68d6-483d-88d0-a227753ad99c

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_f4.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousCA
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_73.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMMulVecIncV
import Theorems.hex_0e.hex_62.Thm_GlobalTheory_LeviModulus_HCoord_hA_zero_r
import Theorems.hex_3a.hex_06.Thm_GlobalTheory_LeviModulus_HCoord_hmat_ext
import Theorems.hex_63.hex_93.Thm_GlobalTheory_LeviModulus_HCoord_hmat_mulVec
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.LeviModulus GlobalTheory.UnipMass
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.LeviModulus GlobalTheory.LeviModulus.HCoord
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}
theorem solution (x : Fin n → AE F E) : hmat σ J x 0 0 = 1 := by
  refine hmat_ext fun v => ?_
  rw [hmat_mulVec, hA_zero_r]; simp
