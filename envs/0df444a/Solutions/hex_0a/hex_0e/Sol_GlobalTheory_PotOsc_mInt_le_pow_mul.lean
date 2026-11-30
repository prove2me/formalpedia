-- Prove2me | solution 1 for GlobalTheory.PotOsc.mInt_le_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:42:09.185829+00:00
-- url     : https://prove2.me/submissions/53520252-5637-4707-8188-2caee4152d39

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentialsStatement
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentials
import Theorems.hex_fe.hex_a8.Thm_GlobalTheory_PotOsc_locDens_congr_phi
import Theorems.hex_97.hex_da.Thm_GlobalTheory_PotOsc_isPsh_congr
import Theorems.hex_1f.hex_65.Thm_GlobalTheory_PotOsc_locDens_rsmul_all
import Theorems.hex_9a.hex_21.Thm_GlobalTheory_PotOsc_smooth_continuous
import Theorems.hex_b7.hex_2b.Thm_GlobalTheory_T_mixed_integral_bound_unit_potentials
import Theorems.hex_75.hex_22.Thm_ReciprocityTheory_AnForm_M_PLAux_smooth_continuous
import Theorems.hex_5d.hex_c7.Thm_ReciprocityTheory_AnForm_M_PLC_locDens_congr_phi
import Theorems.hex_0d.hex_02.Thm_ReciprocityTheory_AnForm_M_existsPartition
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_8b.hex_94.Thm_ReciprocityTheory_AnForm_M_integrableOn_weight
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_b3.hex_27.Thm_ReciprocityTheory_AnForm_M_locDens_le_add
import Theorems.hex_7c.hex_af.Thm_ReciprocityTheory_AnForm_M_mInt_eq_integralWith
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open MeasureTheory
noncomputable section
open GlobalTheory.PotOsc
namespace GlobalTheory.PotOsc
theorem _root_.solution : ∀ (e : ℕ) (X : Type) [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (A : FinHolAtlas e X) (Om : LocPot X) (w : X → ℝ) (u : Fin e → X → ℝ) (M : ℝ),
    1 ≤ M → IsPotential A Om → IsPsh A Om → A.Smooth w → (∀ x, w x ≤ 0) →
    IsPsh A (Om + LocPot.ofFun w) →
    (∀ i, A.Smooth (u i) ∧ (∀ x, -M ≤ u i x ∧ u i x ≤ 0) ∧ IsPsh A (Om + LocPot.ofFun (u i))) →
    mInt A (fun i => Om + LocPot.ofFun (u i)) (fun x => -w x) ≤
      M ^ e * (mInt A (fun _ => Om) (fun x => -w x) + e * mInt A (fun _ => Om) (fun _ => 1)) := by
  intro e X _ _ _ A Om w u M hM hO hOp hw hw0 hwp hu
  have hM0 : 0 < M := by linarith
  set v : Fin e → X → ℝ := fun i x => u i x / M with hv
  set Φ : Fin e → LocPot X := fun i => Om + LocPot.ofFun (u i) with hΦ
  set Ψ : Fin e → LocPot X := fun i => Om + LocPot.ofFun (v i) with hΨ
  set Θ : Fin e → LocPot X := fun _ => Om.rsmul (M - 1) with hΘ
  have hΦ1 : ∀ i, IsPotential A (Φ i) := fun i =>
    isPotentialAdd A _ _ hO (isPotential_ofFun A _ (hu i).1)
  have hΦ2 : ∀ i, IsPsh A (Φ i) := fun i => (hu i).2.2
  have hvs : ∀ i, A.Smooth (v i) := fun i j => (hu i).1 j |>.div_const M
  have hΨ1 : ∀ i, IsPotential A (Ψ i) := fun i =>
    isPotentialAdd A _ _ hO (isPotential_ofFun A _ (hvs i))
  have hΘ1 : ∀ i, IsPotential A (Θ i) := fun _ => isPotentialRsmul A _ Om hO
  have hΘ2 : ∀ i, IsPsh A (Θ i) := fun _ => isPshRsmul A _ Om (by linarith) hO hOp
  have hΨ2 : ∀ i, IsPsh A (Ψ i) := by
    intro i
    have h1 : IsPsh A ((Φ i).rsmul (1 / M)) :=
      isPshRsmul A _ _ (by positivity) (hΦ1 i) (hΦ2 i)
    have h2 : IsPsh A (Om.rsmul (1 - 1 / M)) :=
      isPshRsmul A _ Om (by rw [sub_nonneg, div_le_one hM0]; exact hM) hO hOp
    have h3 := isPshAdd A _ _ (isPotentialRsmul A _ _ (hΦ1 i)) (isPotentialRsmul A _ Om hO) h1 h2
    refine isPsh_congr h3 (fun x => ?_) (fun x => ?_)
    · show (Om.U x ∩ Set.univ) ∩ Om.U x = Om.U x ∩ Set.univ
      simp
    · funext z
      show 1 / M * (Om.φ x z + u i z) + (1 - 1 / M) * Om.φ x z = Om.φ x z + u i z / M
      field_simp
      ring
  have hvb : ∀ i, A.Smooth (v i) ∧ (∀ x, -1 ≤ v i x ∧ v i x ≤ 0) ∧
      IsPsh A (Om + LocPot.ofFun (v i)) := by
    intro i
    refine ⟨hvs i, fun x => ⟨?_, ?_⟩, hΨ2 i⟩
    · show -1 ≤ u i x / M
      rw [le_div_iff₀ hM0]; linarith [((hu i).2.1 x).1]
    · show u i x / M ≤ 0
      exact div_nonpos_of_nonpos_of_nonneg ((hu i).2.1 x).2 hM0.le
  have hcl := GlobalTheory.T.mixed_integral_bound_unit_potentials e X A Om w v hO hOp hw hw0 hwp hvb

  have hpt : ∀ j, ∀ y ∈ (A.chart j).target, locDens A Φ j y ≤ M ^ e * locDens A Ψ j y := by
    intro j y hy
    have h1 := locDens_le_add A Φ Θ hΦ1 hΦ2 hΘ1 hΘ2 j hy
    have h2 : locDens A (fun i => Φ i + Θ i) j y = locDens A (fun i => (Ψ i).rsmul M) j y := by
      refine locDens_congr_phi (fun i => ?_) j y
      funext x z
      show (Om.φ x z + u i z) + (M - 1) * Om.φ x z = M * (Om.φ x z + u i z / M)
      field_simp
      ring
    rw [h2, locDens_rsmul_all] at h1
    exact h1
  have hgc : Continuous fun x => -w x := (smooth_continuous hw).neg
  have hgΦ := mIntegrableCont A Φ hΦ1 _ hgc
  have hgΨ := mIntegrableCont A Ψ hΨ1 _ hgc
  have hne : Nonempty (ChartPartition A) := existsPartition A
  have hcmp : mInt A Φ (fun x => -w x) ≤ M ^ e * mInt A Ψ (fun x => -w x) := by
    rw [mInt_eq_integralWith A _ hne, mInt_eq_integralWith A _ hne]
    unfold integralWith
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_weight A hne.some Φ _ hgΦ j)
      ((integrableOn_weight A hne.some Ψ _ hgΨ j).const_mul _)
      (A.chart j).open_target.measurableSet fun y hy => ?_
    have ha : 0 ≤ hne.some.χ j ((A.chart j).symm y) * -w ((A.chart j).symm y) :=
      mul_nonneg (hne.some.nonneg j _) (neg_nonneg.2 (hw0 _))
    have := mul_le_mul_of_nonneg_left (hpt j y hy) ha
    calc _ = hne.some.χ j ((A.chart j).symm y) * -w ((A.chart j).symm y) * locDens A Φ j y := rfl
      _ ≤ _ := this
      _ = _ := by ring
  calc mInt A Φ (fun x => -w x) ≤ M ^ e * mInt A Ψ (fun x => -w x) := hcmp
    _ ≤ _ := mul_le_mul_of_nonneg_left hcl (pow_nonneg hM0.le e)
end GlobalTheory.PotOsc
