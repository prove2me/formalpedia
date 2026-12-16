-- Prove2me | solution 1 for GlobalTheory.RSLocalPart.det_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:31:37.80242+00:00
-- url     : https://prove2.me/submissions/546e67f9-0e86-41fe-b54a-ed983f1d1a85

import Mathlib
import Definitions.hex_2a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DifferentiableIntegralMulCpow
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_84.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MirSet
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_90.hex_3c.Thm_GlobalTheory_SmGL_mem_unipB
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.CuspRep GlobalTheory.CellDec GlobalTheory.RSTheta GlobalTheory.ThetaPoisson
  GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
open scoped ComplexConjugate nonZeroDivisors ENNReal Pointwise ComplexOrder
open GlobalTheory GlobalTheory.RSLocalPart
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
namespace GlobalTheory.RSLocalPart
theorem _root_.solution {u : GA E a} (hu : u ∈ NA E a) : u.val.det = 1 := by
  obtain ⟨h1, h2⟩ := (GlobalTheory.SmGL.mem_unipB _).1 hu
  rw [Matrix.det_of_isUpperTriangular fun i j hij => h1 i j hij]
  exact Finset.prod_eq_one fun i _ => h2 i
end GlobalTheory.RSLocalPart
