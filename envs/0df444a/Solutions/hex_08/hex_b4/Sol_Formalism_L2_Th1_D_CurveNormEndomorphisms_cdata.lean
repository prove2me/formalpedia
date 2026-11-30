-- Prove2me | solution 1 for Formalism.L2.Th1.D.CurveNormEndomorphisms.cdata
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:13:37.532417+00:00
-- url     : https://prove2.me/submissions/0375c5b2-d1a2-43f3-af30-b38110474e12

import Definitions.hex_d5.hex_f5.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionRelation
import Definitions.hex_b2.hex_86.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_HomotheticLatticeIntegralS2
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Theorems.hex_71.hex_02.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_mul_bar
import Theorems.hex_85.hex_09.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_normInt_cast
import Theorems.hex_82.hex_7f.Thm_Formalism_G_LogP_hs2
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_13.hex_72.Thm_Formalism_InvariantFactorPaths_G7_GramFrameCompositionLinFacts_hs2
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_88.hex_50.Thm_Formalism_L2_Th1_D_Pair_hs2
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_cc.hex_ef.Thm_Formalism_L2_Th1_F_endoZInstance
import Theorems.hex_2f.hex_94.Thm_Formalism_L2_Th1_F_hasCMByIsogeny
import Theorems.hex_26.hex_5b.Thm_Formalism_L2_Th1_F_hasCMByStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension omegaK)
open Formalism.L2.Th1.A (shortW logSer expSer wpReg xS xPlus)
open Formalism.L2.Th1.C (HasSecondLogDeriv wpShift IsEndoZ IsEndoCurve wTr)
open Formalism.L2.Th1.D.CurveNormEndomorphisms
namespace Formalism.L2.Th1.D.CurveNormEndomorphisms
theorem _root_.solution {dK : ℕ} (L : PeriodPair) (hmod : dK % 4 = 3) (hCM : Formalism.L2.Th1.CM.HasCMBy dK L)
    (m n : ℤ) (hN : normInt dK m n ≠ 0) :
    ∃ (S : Finset ℂ) (neg : S → S), ((S.card : ℤ) + 1 = normInt dK m n) ∧
      (∀ P : S, ((S.card + 1 : ℕ) : ℂ) * (P : ℂ) ∈ L.lattice ∧ (P : ℂ) ∉ L.lattice) ∧
      (∀ P : S, L.weierstrassP (neg P : ℂ) = L.weierstrassP (P : ℂ) ∧
        L.derivWeierstrassP (neg P : ℂ) = -L.derivWeierstrassP (P : ℂ)) ∧
      IsEndoZ (Formalism.L2.Th1.F.pSeries L) neg (fun P : S => L.weierstrassP (P : ℂ))
        (fun P : S => Formalism.L2.Th1.F.taylor0 (fun z => L.weierstrassP (z + (P : ℂ))))
        ((m : ℂ) + (n : ℂ) * omegaK dK) ∧
      ((m : ℂ) + (n : ℂ) * omegaK dK) * ((m : ℂ) + (n : ℂ) * (1 - omegaK dK)) = (S.card : ℂ) + 1 ∧
      ((m : ℂ) + (n : ℂ) * omegaK dK) *
          (((m : ℂ) + (n : ℂ) * omegaK dK) - ((m : ℂ) + (n : ℂ) * (1 - omegaK dK))) *
          Formalism.L2.Th1.F.s2 L = ∑ P : S, L.weierstrassP (P : ℂ) := by
  have hmn : (m, n) ≠ (0, 0) := by
    intro h
    rw [Prod.mk.injEq] at h
    apply hN
    rw [h.1, h.2]
    simp [normInt]
  have hd : 0 < dK := by omega
  obtain ⟨S, hS, hcard, -, hs2⟩ := Formalism.L2.Th1.F.hasCMByIsogeny dK L hCM m n hmn hd
  obtain ⟨hst, hnorm⟩ := Formalism.L2.Th1.F.hasCMByStable dK L hCM m n
  have hprod : ((m : ℂ) + (n : ℂ) * omegaK dK) * ((m : ℂ) + (n : ℂ) * (1 - omegaK dK)) =
      (S.card : ℂ) + 1 := by
    rw [mul_bar]
    have := congrArg (fun x : ℝ => (x : ℂ)) hcard
    push_cast at this
    rw [this]
  have ha0 : (m : ℂ) + (n : ℂ) * omegaK dK ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hprod
    have h1 : ((S.card + 1 : ℕ) : ℂ) = 0 := by push_cast; exact hprod.symm
    exact (Nat.succ_ne_zero _) (Nat.cast_eq_zero.mp h1)
  obtain ⟨neg, hneg, hE⟩ := Formalism.L2.Th1.F.endoZInstance L _ S ha0 hst hS
  refine ⟨S, neg, ?_, ?_, ?_, hE, hprod, ?_⟩
  · have : (((S.card : ℤ) + 1 : ℤ) : ℝ) = ((normInt dK m n : ℤ) : ℝ) := by
      rw [normInt_cast hmod, ← hcard]
      push_cast
      ring
    exact_mod_cast this
  · intro P
    refine ⟨?_, (hS.1 P P.2).2⟩
    have hbar := (Formalism.L2.Th1.F.hasCMByStable dK L hCM (m + n) (-n)).1
    have h1 := hbar _ (hS.1 P P.2).1
    have e : ((S.card + 1 : ℕ) : ℂ) * (P : ℂ) =
        (((m + n : ℤ) : ℂ) + ((-n : ℤ) : ℂ) * omegaK dK) *
          (((m : ℂ) + (n : ℂ) * omegaK dK) * (P : ℂ)) := by
      push_cast
      rw [← hprod]
      ring
    rw [e]
    exact h1
  · intro P
    have e : (neg P : ℂ) = -(P : ℂ) + ((⟨_, hneg P⟩ : L.lattice) : ℂ) := by
      simp
    constructor
    · rw [e, L.weierstrassP_add_coe, L.weierstrassP_neg]
    · rw [e, L.derivWeierstrassP_add_coe, L.derivWeierstrassP_neg]
  · rw [Finset.sum_coe_sort S (fun P => L.weierstrassP P), ← hs2, hnorm]
    have := mul_bar dK (m : ℂ) (n : ℂ)
    push_cast
    linear_combination (-Formalism.L2.Th1.F.s2 L) * this
end Formalism.L2.Th1.D.CurveNormEndomorphisms
