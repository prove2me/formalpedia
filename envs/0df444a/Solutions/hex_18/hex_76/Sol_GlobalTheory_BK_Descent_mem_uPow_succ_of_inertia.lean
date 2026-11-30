-- Prove2me | solution 1 for GlobalTheory.BK.Descent.mem_uPow_succ_of_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:45:26.684619+00:00
-- url     : https://prove2.me/submissions/3df5e00a-ba54-408e-b73c-b19b3fc3131f

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
import Theorems.hex_29.hex_89.Thm_GlobalTheory_BK_Descent_red_act
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
import Theorems.hex_f1.hex_6c.Thm_GlobalTheory_BK_mem_uPow_iff_exists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.BK.Hom.onPol_cls
attribute [local simp] GlobalTheory.BK.coe_Eunit
attribute [local simp] GlobalTheory.BK.hat_coe



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BK
open PowerSeries Filter Topology Matrix
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K]
  [IsUnitBall O K] {l e a : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
  [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [NeZero a] [TameDescentExponentData K l e a]
open GlobalTheory.BK.Descent
variable {P : PhiMod O K l e a ι} (Δ : Descent P)
namespace GlobalTheory.BK.Descent
theorem _root_.solution {j : ℕ} {w : Vec K a ι} (hw : w ∈ uPow K a ι j)
    (hinv : ∀ ζ, Δ.act (TameGal.inertia ζ) w = w) (hc : ∀ τ, -(j : ZMod e) ∉ Δ.chars τ) :
    w ∈ uPow K a ι (j + 1) := by
  obtain ⟨w', rfl⟩ := mem_uPow_iff_exists.1 hw
  have key : ∀ ζ τ i, C ((TameGal.inertia ζ : TameGal K l e a).root τ) ^ j *
      Δ.act (TameGal.inertia ζ) w' τ i = w' τ i := by
    intro ζ τ i
    have h := Δ.act_smul_tot (TameGal.inertia ζ) ((fun _ => X) ^ j) w'
    rw [map_pow, ringAct_X] at h
    have h2 := congrFun (congrFun
      ((show Δ.act _ ((X : K⟦X⟧) ^ j • w') = _ from h).symm.trans (hinv ζ)) τ) i
    simp only [Pi.smul_apply', Pi.smul_apply, Pi.pow_apply, smul_eq_mul, mul_pow] at h2
    exact mul_left_cancel₀ (pow_ne_zero j X_ne_zero) (by linear_combination h2)
  have hred : ∀ ζ τ, ((TameGal.inertia ζ : TameGal K l e a).root τ) ^ j •
      Δ.actD (TameGal.inertia ζ) (red w') τ = red w' τ := by
    intro ζ τ
    ext i
    have h := congrArg constantCoeff (key ζ τ i)
    rw [map_mul, map_pow, constantCoeff_C] at h
    rw [← Δ.red_act]
    exact h
  have hzero : ∀ τ, red w' τ = 0 := by
    intro τ
    by_contra hne
    refine hc τ ⟨red w', hne, fun ζ => ?_⟩
    have hdvd : e ∣ (-(j : ZMod e)).val + j := by
      rw [← ZMod.natCast_eq_zero_iff]
      push_cast
      rw [ZMod.natCast_zmod_val]
      ring
    obtain ⟨k, hk⟩ := hdvd
    rw [← hred ζ τ, smul_smul, ← pow_add, hk, pow_mul, TameGal.root_pow, one_pow, one_smul]
  intro τ i
  have h0 : constantCoeff (w' τ i) = 0 := congrFun (hzero τ) i
  change (X : K⟦X⟧) ^ (j + 1) ∣ X ^ j * w' τ i
  rw [pow_succ]
  exact mul_dvd_mul_left _ (X_dvd_iff.2 h0)
end GlobalTheory.BK.Descent
