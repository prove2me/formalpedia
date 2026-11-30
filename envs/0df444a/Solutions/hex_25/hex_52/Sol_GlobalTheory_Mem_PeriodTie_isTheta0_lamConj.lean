-- Prove2me | solution 1 for GlobalTheory.Mem.PeriodTie.isTheta0_lamConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T22:41:15.642291+00:00
-- url     : https://prove2.me/submissions/1c2b6cb3-55a5-4f0f-80f6-53d5f0646f0b

import Mathlib
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_90.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HasRationalTorsionIffMemRange
import Definitions.hex_bc.hex_d4.Def_Formalism_LocalToGlobal_GlobalTheory_LinkTiesTh
import Definitions.hex_4b.hex_2b.Def_Formalism_LocalToGlobal_GlobalTheory_NormSqLatticeFunctionEq
import Definitions.hex_20.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HalfPeriodThetaDifferentiableAndSignedTranslateI
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
import Theorems.hex_1b.hex_14.Thm_GlobalTheory_Mem_PeriodTie_isTheta0_lamOf
import Theorems.hex_da.hex_2b.Thm_GlobalTheory_Mem_PeriodTie_isTheta0_conj
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_c4.hex_9d.Thm_Formalism_MainNotions_UnusedSlot33_HK_conj_conj
import Theorems.hex_8a.hex_97.Thm_GlobalTheory_HomDual_conj_conj
import Theorems.hex_e3.hex_ab.Thm_GlobalTheory_MeanSquareConj_evenTheta_conjugateLattice
import Theorems.hex_85.hex_92.Thm_GlobalTheory_ThetaConj_conj_conj_lat
import Theorems.hex_20.hex_80.Thm_GlobalTheory_ThetaConj_evenTheta_conjugateLattice
import Theorems.hex_e5.hex_ef.Thm_GlobalTheory_ThetaConj_isLat_lamOf
import Theorems.hex_7c.hex_cf.Thm_GlobalTheory_ThetaConj_twoTorsionCMPoint_complexConj
import Theorems.hex_84.hex_10.Thm_GlobalTheory_TraceDualFamily_conj_conj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.PeriodTie
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob GlobalTheory.Mem.TruePeriods
namespace GlobalTheory.Mem.PeriodTie
theorem _root_.solution {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t : ℂ} {M : IntermediateField ℚ ℂ} (h : Crv D cc δ)
    (hM : DataIn D (tor0 D cc δ) M) (ρ : M →ₐ[ℚ] ℂ) (ht : GL3Theta.IsTwoTorsionPointUnkilled D (lamConj M ρ (lamOf D cc δ)) t) :
    GL3Theta.IsTheta0 D.host.d (lamConj M ρ (lamOf D cc δ)) (GL3Theta.th0 (lamConj M ρ (lamOf D cc δ)) t) := by
  obtain ⟨cc', δ', h', e | e⟩ := lamConj_cases h hM ρ
  · rw [e] at ht ⊢; exact isTheta0_lamOf h' ht
  · have h1 := GlobalTheory.ThetaConj.twoTorsionCMPoint_complexConj ht
    rw [e] at h1
    have h2 := isTheta0_conj (isTheta0_lamOf h' h1)
    rw [← GlobalTheory.ThetaConj.evenTheta_conjugateLattice (GlobalTheory.ThetaConj.isLat_lamOf h'), ← e, GlobalTheory.ThetaConj.conj_conj_lat,
      Complex.conj_conj] at h2
    exact h2
end GlobalTheory.Mem.PeriodTie
