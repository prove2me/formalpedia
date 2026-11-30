-- Prove2me | solution 1 for PI.BeConjNormW.core_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:43.264697+00:00
-- url     : https://prove2.me/submissions/0e8cea82-8cde-4043-adb4-29cdd0bfbb08

import Mathlib
import Definitions.hex_18.hex_a1.Def_Formalism_PeriodIntegrals_BeConjNorm
import Definitions.hex_39.hex_48.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_Development
import Definitions.hex_73.hex_e6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ConjugateNormBound_BeConjNormOfIntInv
import Theorems.hex_65.hex_be.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_add_mulBy
import Theorems.hex_f2.hex_ea.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_be_add_left
import Theorems.hex_e9.hex_7a.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_be_add_right
import Theorems.hex_38.hex_f3.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_constantCoeff_formalSMul
import Theorems.hex_83.hex_f4.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_constantCoeff_var
import Theorems.hex_ff.hex_3e.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_int_X
import Theorems.hex_26.hex_da.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_int_mulBy_of
import Theorems.hex_27.hex_06.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_mulBy_mulBy
import Theorems.hex_7f.hex_0f.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_mulBy_one
import Theorems.hex_07.hex_49.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_natCast_dense_p_adic
import Theorems.hex_98.hex_7f.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_norm_units_closed_form
import Theorems.hex_1e.hex_a0.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_norm_units_equivalence
import Theorems.hex_79.hex_59.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_norm_units_substitution
import Theorems.hex_69.hex_a8.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_sAdd
import Theorems.hex_4b.hex_7a.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_sSymm
import Theorems.hex_2f.hex_07.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_sTrans
import Theorems.hex_1c.hex_e9.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_sb_X
import Theorems.hex_36.hex_25.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_sb_mulBy
import Theorems.hex_17.hex_b0.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_units_i
import Theorems.hex_43.hex_37.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_units_ii
import Theorems.hex_30.hex_91.Thm_PI_PhNormUnits_UnitaryGroupMassFormula_units_iv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.BeConjNormW
open PI.PhNormUnits PI.PhNormUnits.UnitaryGroupMassFormula
variable {p : ℕ} [Fact p.Prime]
namespace PI.BeConjNormW
theorem _root_.solution (hI : IntInv) (hL : LinCoeff) : StepCore := by
  intro p _ l ex ph hl0 hex0 hinv hph S hswap hadd hintS hIA hnm hdec hnorm hB
  have hE := norm_units_equivalence
  have hSub := norm_units_substitution
  have hC := norm_units_closed_form
  have hD := natCast_dense_p_adic
  have z0 := constantCoeff_var (p := p) (0 : Fin 2)
  have z1 := constantCoeff_var (p := p) (1 : Fin 2)
  have hInv : ∀ c : ℂ_[p], ‖c‖ = 1 → IntegralMv (mulBy l ex c (Xv ()) : MvPowerSeries Unit ℂ_[p]) →
      IntegralMv (mulBy l ex c⁻¹ (Xv ()) : MvPowerSeries Unit ℂ_[p]) := by
    intro c hc hcI
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have hs0 : ∀ i : Unit, MvPowerSeries.constantCoeff
        ((fun _ => (mulBy l ex c (Xv ()) : MvPowerSeries Unit ℂ_[p])) i) = 0 :=
      fun _ => constantCoeff_formalSMul hex0 hinv _ _ (constantCoeff_var ())
    have hcomp := sb_mulBy (fun _ => (mulBy l ex c (Xv ()) : MvPowerSeries Unit ℂ_[p])) hs0 hex0 hinv c⁻¹
      (Xv ()) (constantCoeff_var ())
    rw [sb_X _ hs0] at hcomp
    rw [mulBy_mulBy hex0 hinv _ _ _ (constantCoeff_var ()), inv_mul_cancel₀ hc0, mulBy_one hex0 hinv _ (constantCoeff_var ())] at hcomp
    have key := hI p (mulBy l ex c (Xv ())) (mulBy l ex c⁻¹ (Xv ())) (constantCoeff_formalSMul hex0 hinv _ _ (constantCoeff_var ()))
      (constantCoeff_formalSMul hex0 hinv _ _ (constantCoeff_var ())) (by rw [hL p l ex hex0 hinv c]; exact hc) (fun n => hcI _) hcomp
    intro e
    have he : e = Finsupp.single () (e ()) := Finsupp.ext fun u => by cases u; simp
    unfold IsIntP
    rw [he]
    exact key (e ())
  have hU : ∀ β ∈ S, ‖β.1‖ = 1 → Simeq (be l ex ph (mulBy l ex β.1 (Xv 0)) (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p])
      (be l ex ph (Xv 0) (mulBy l ex β.2 (Xv 1))) := by
    intro β hβ h1
    obtain ⟨n, hn⟩ := hnm β hβ
    have hβ1 : β.1 ≠ 0 := by intro h0; rw [h0, norm_zero] at h1; exact zero_ne_one h1
    have hw : IntegralMv (mulBy l ex β.1⁻¹ (Xv 1) : MvPowerSeries (Fin 2) ℂ_[p]) :=
      int_mulBy_of hSub hex0 hinv β.1⁻¹ (hInv β.1 h1 (hintS β hβ)) _ z1 (int_X 1)
    exact units_iv hE hSub hex0 hinv β.1 β.2 hβ1 hw
      (sTrans hE (units_i hE hSub hex0 hinv hIA _ _ (hnorm β hβ))
        (units_ii hE hSub hC hD hex0 hinv hph hIA hB _ _ n hn))
  intro α hα
  obtain ⟨β, hβ, γ, hγ, hb1, hg1, rfl⟩ := hdec α hα
  have iM : ∀ c, IntegralMv (mulBy l ex c (Xv ()) : MvPowerSeries Unit ℂ_[p]) → ∀ i : Fin 2,
      IntegralMv (mulBy l ex c (Xv i) : MvPowerSeries (Fin 2) ℂ_[p]) :=
    fun c hc i => int_mulBy_of hSub hex0 hinv c hc _ (constantCoeff_var i) (int_X i)
  simp only [Prod.fst_add, Prod.snd_add]
  rw [← add_mulBy hex0 hinv _ _ _ z0, ← add_mulBy hex0 hinv _ _ _ z1]
  refine sTrans hE (be_add_left hSub hex0 hinv hB _ _ _ (constantCoeff_formalSMul hex0 hinv _ _ z0) (constantCoeff_formalSMul hex0 hinv _ _ z0)
    z1 (iM _ (hintS β hβ) 0) (iM _ (hintS γ hγ) 0) (int_X 1)) ?_
  refine sTrans hE (sAdd hE (hU β hβ hb1) (hU γ hγ hg1)) ?_
  exact sSymm hE (be_add_right hSub hex0 hinv hB _ _ _ (constantCoeff_formalSMul hex0 hinv _ _ z1) (constantCoeff_formalSMul hex0 hinv _ _ z1) z0
    (iM β.2 (hintS β.swap (hswap β hβ)) 1) (iM γ.2 (hintS γ.swap (hswap γ hγ)) 1) (int_X 0))
end PI.BeConjNormW
