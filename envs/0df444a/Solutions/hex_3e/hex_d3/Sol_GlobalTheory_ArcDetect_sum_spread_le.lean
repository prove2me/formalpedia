-- Prove2me | solution 1 for GlobalTheory.ArcDetect.sum_spread_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:06:24.813867+00:00
-- url     : https://prove2.me/submissions/26711ab5-308b-483d-b9bd-9e6c170ce7d4

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_0c.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SecEqOfSecBCIdOne
import Definitions.hex_cf.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FreqRealNonnegIntegral
import Definitions.hex_91.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_NonemptyUnifWitnessDataOfIsUnf
import Definitions.hex_24.hex_04.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFjNeZeroAtSplitPoint
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TransvInOfHasPrinc
import Definitions.hex_af.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SumReCmTypeEqHalfTrace
import Definitions.hex_3d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmLettersIsLieBasisAlongArcStatement
import Definitions.hex_ee.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCoeffNeZeroOfFourierJacobiArcDatumStatement
import Definitions.hex_b7.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsCmArcDataAtSplitIsotropicPointStatement
import Definitions.hex_0b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsFamilyMemberFunctionalNeZero
import Theorems.hex_27.hex_a8.Thm_GlobalTheory_ArcDetect_iSup_sub_iInf_le
import Theorems.hex_a2.hex_10.Thm_GlobalTheory_ArcDetect_sum_cm
import Theorems.hex_9a.hex_66.Thm_GlobalTheory_ArcDetect_card_cm
import Theorems.hex_cd.hex_bb.Thm_GlobalTheory_ArcDetect_invFun_relab
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3a.hex_23.Thm_GlobalTheory_FramePeriod_cmType
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_a6.hex_e2.Thm_GlobalTheory_LatticeCovolumeL2_key
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_45.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_FD_BlockIdentityExpansion_key
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcDetect
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.ArcDetect
theorem _root_.solution {r : ℕ} (hr : 0 < r) (U : Unf Xo c c.F.val.toRingHom r) (hU : IsUnf U)
    (a : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (k : U.Comp) :
    ∑ τ, (U.X k).spread (laU U a n k) τ ≤ (absA Dw a : ℝ) + (fdeg E : ℝ) * n := by
  obtain ⟨hrk, hk, -⟩ := hU
  obtain ⟨hp, hΨ⟩ := hk k
  let B : (E →+* ℂ) → ℕ := fun τ => ∑ i : Fin (Dw.mult τ), a (τ, (i : ℕ))
  have hB : ∀ τ i, i < Dw.mult τ → a (τ, i) ≤ B τ := fun τ i hi =>
    Finset.single_le_sum (f := fun i : Fin (Dw.mult τ) => a (τ, (i : ℕ))) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ ⟨i, hi⟩)
  have h1 : ∀ τ : (U.X k).Ψ, (U.X k).spread (laU U a n k) τ ≤ ((B τ.1 + B (conjEmb τ.1) : ℕ) : ℝ) + n := by
    intro τ
    have m1 : Dw.mult τ.1 = Dw.p := if_pos ((hΨ _).1 τ.2)
    have m2 : Dw.mult (conjEmb τ.1) = Dw.q :=
      if_neg fun h => ((U.X k).cmType τ.1).1 τ.2 ((hΨ _).2 h)
    have hn : ((n / 2 : ℕ) : ℝ) + ((n / 2 : ℕ) : ℝ) ≤ n := by
      have : n / 2 + n / 2 ≤ n := by omega
      exact_mod_cast this
    have key : ∀ i, -((B (conjEmb τ.1) : ℤ) + ((n / 2 : ℕ) : ℤ)) ≤ laU U a n k τ i ∧
        laU U a n k τ i ≤ (B τ.1 : ℤ) + ((n / 2 : ℕ) : ℤ) := by
      intro i
      have hi := i.2
      unfold laU
      rw [invFun_relab, invFun_relab]
      split_ifs with h
      · have a1 := hB τ.1 ((i : ℕ) - (U.X k).p0) (by omega)
        constructor <;> omega
      · have a2 := hB (conjEmb τ.1) ((U.X k).p0 - 1 - (i : ℕ)) (by omega)
        constructor <;> omega
    refine (iSup_sub_iInf_le hr _ ((B τ.1 : ℝ) + ((n / 2 : ℕ) : ℝ))
      ((B (conjEmb τ.1) : ℝ) + ((n / 2 : ℕ) : ℝ)) (fun i => ?_) (fun i => ?_)).trans ?_
    · have h1 := (Int.cast_le (R := ℝ)).2 (key i).2
      rwa [Int.cast_add, Int.cast_natCast, Int.cast_natCast] at h1
    · exact_mod_cast (key i).1
    · rw [Nat.cast_add]; linarith
  refine (Finset.sum_le_sum fun τ _ => h1 τ).trans ?_
  rw [Finset.sum_add_distrib, ← Nat.cast_sum, sum_cm (U.X k) B, Finset.sum_const, Finset.card_univ, card_cm,
    nsmul_eq_mul]
  rfl
end GlobalTheory.ArcDetect
