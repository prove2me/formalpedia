-- Prove2me | solution 1 for GlobalTheory.PotOsc.locDens_rsmul_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:28:04.976134+00:00
-- url     : https://prove2.me/submissions/5c1d3a0d-6669-4eff-aaa8-4f11753501d1

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundUnitPotentialsStatement
import Definitions.hex_b8.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedIntegralBoundScaledPotentials
import Theorems.hex_45.hex_7b.Thm_P2M_ReciprocityTheory_AnForm_M_hessC_const_mul__03a5d330ff52
import Theorems.hex_50.hex_b2.Thm_ReciprocityTheory_AnForm_A_mdisc_mul_mul
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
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
open GlobalTheory GlobalTheory.PotOsc
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.PotOsc
theorem _root_.solution (Ψ : Fin e → LocPot X) (c : ℝ) (j : Fin A.n) (y : Fin e → ℂ) :
    locDens A (fun i => (Ψ i).rsmul c) j y = c ^ e * locDens A Ψ j y := by
  unfold locDens maDens
  have h : (fun i => hessC (fun y' => ((Ψ i).rsmul c).φ ((A.chart j).symm y)
      ((A.chart j).symm y')) y) = fun i => ((c : ℂ) • (1 : Matrix (Fin e) (Fin e) ℂ)) *
        hessC (fun y' => (Ψ i).φ ((A.chart j).symm y) ((A.chart j).symm y')) y * 1 := by
    funext i
    rw [Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
    exact hessC_const_mul' c _ y
  simp only [h]
  rw [ReciprocityTheory.AnForm.A.mdisc_mul_mul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin]
  simp only [mul_one]
  rw [← Complex.ofReal_pow, Complex.re_ofReal_mul]
  ring
end GlobalTheory.PotOsc
