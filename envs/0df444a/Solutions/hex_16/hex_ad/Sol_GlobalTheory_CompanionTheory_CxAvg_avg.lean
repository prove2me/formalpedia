-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CxAvg.avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:51:39.108475+00:00
-- url     : https://prove2.me/submissions/7243c744-dc85-4f53-acfb-3b0519b7d08b

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_49.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundFacts
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
import Definitions.hex_81.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandPairConvolution_Unimod
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
import Theorems.hex_89.hex_66.Thm_GlobalTheory_CompanionTheory_CxAvg_gram_nonneg
import Theorems.hex_3a.hex_35.Thm_GlobalTheory_CompanionTheory_CxAvg_gram_isUnit
import Theorems.hex_e0.hex_d9.Thm_GlobalTheory_CompanionTheory_CxAvg_gram_invariant
import Theorems.hex_b4.hex_3d.Thm_GlobalTheory_CompanionTheory_CxAvg_sqrt_commute
import Theorems.hex_1f.hex_2c.Thm_GlobalTheory_CompanionTheory_CxAvg_adjoint_clm
import Theorems.hex_a6.hex_a8.Thm_GlobalTheory_CompanionTheory_CxAvg_continuous_fK
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_f3.hex_ad.Thm_GlobalTheory_BesselCompare_gram_isUnit
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Kronecker InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CxAvg
open PositivityTheory.RgTw (Mat hb)
open PositivityTheory.RgBcC
variable {n : ℕ}
local notation "KU" n => Matrix.unitaryGroup (Fin n) ℂ
namespace GlobalTheory.CompanionTheory.CxAvg
theorem _root_.solution : Avg := by
  intro n lam
  have hF := continuous_fK (n := n) lam
  have hG : gramQ lam = gram (MeasureTheory.Measure.haar : Measure (KU n)) (fK lam) := rfl
  have hQ : sqQ lam = CFC.sqrt (gram (MeasureTheory.Measure.haar : Measure (KU n)) (fK lam)) := rfl
  have hG0 : 0 ≤ gram (MeasureTheory.Measure.haar : Measure (KU n)) (fK lam) := gram_nonneg _ hF
  have hs : sqQ lam * sqQ lam = gramQ lam := by
    rw [hQ, hG]
    exact CFC.sqrt_mul_sqrt_self _ hG0
  refine ⟨?_, ?_, hs, fun k => ?_, ?_⟩
  · have hu : IsUnit (gram (MeasureTheory.Measure.haar : Measure (KU n)) (fK lam)) := gram_isUnit _ hF
    rw [← hG, ← hs] at hu
    exact ((Commute.refl _).isUnit_mul_iff.1 hu).1
  · rw [hQ]
    exact (CFC.sqrt_nonneg _).isSelfAdjoint
  · rw [hG]
    exact gram_invariant _ hF k
  · intro U hU hc
    rw [hQ]
    refine sqrt_commute _ hF (clm lam U) ?_ ?_ fun k => ?_
    · rw [adjoint_clm, ← clm_mul, Matrix.mem_unitaryGroup_iff'.1 hU, clm_one]
    · rw [adjoint_clm, ← clm_mul, Matrix.mem_unitaryGroup_iff.1 hU, clm_one]
    · show clm lam U * clm lam (fr0 lam k.1) = clm lam (fr0 lam k.1) * clm lam U
      rw [← clm_mul, ← clm_mul, hc k]
end GlobalTheory.CompanionTheory.CxAvg
