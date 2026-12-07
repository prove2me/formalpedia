-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_inv_col_84436fb6bf84
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:41:05.45601+00:00
-- url     : https://prove2.me/submissions/c1b879ba-9da6-4ef9-88b5-08f5c68bc2d9

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_11.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ConjugatedMatrixUnitEntries
import Theorems.hex_f2.hex_fc.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__ConjAdapted_rev_outer_b77b17b0f10d
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d8.hex_95.Thm_Formalism_PairingDivisionLocalBalance_GeV_one
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_InertParity_Ev_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
variable {R : Type*} [Ring R] {n m : ℕ} {G W : Matrix (Fin n) (Fin n) R}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
theorem _root_.solution (h2 : 2 * m ≤ n) (hG : GramShape m G) (hWG : W * G = 1) (a q : Fin n) (hq : Outer m q)
    (hne : W a q ≠ 0) : a.val + q.val + 1 = n := by
  have hql := q.isLt
  have hout := rev_outer q hq h2
  have hrq : q.val + (Fin.rev q).val + 1 = n := by rw [Fin.val_rev]; omega
  have key : (W * G) a (Fin.rev q) = W a q := by
    rw [Matrix.mul_apply, Finset.sum_eq_single q]
    · rw [hG.one _ _ hq hrq, mul_one]
    · intro b _ hb
      have hz : G b (Fin.rev q) = 0 := by
        by_contra hc
        by_cases hbo : Outer m b
        · have h3 := hG.out _ _ hbo hc
          apply hb
          apply Fin.ext
          rw [Fin.val_rev] at h3
          omega
        · exact hG.mid _ _ hbo hc hout
      rw [hz, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ q) h
  rw [hWG] at key
  rw [← key] at hne
  by_contra hcon
  apply hne
  apply Matrix.one_apply_ne
  intro h
  apply hcon
  rw [h, Fin.val_rev]
  omega
end GlobalTheory.CompanionTheory.Hypotheses₂.ConjAdapted
