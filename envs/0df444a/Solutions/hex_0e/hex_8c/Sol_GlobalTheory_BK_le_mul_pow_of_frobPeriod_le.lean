-- Prove2me | solution 1 for GlobalTheory.BK.le_mul_pow_of_frobPeriod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T22:45:28.306122+00:00
-- url     : https://prove2.me/submissions/7a38f197-b63c-4a7d-adfc-188be0d7fb46

import Mathlib
import Definitions.hex_39.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsAlgebraMapEqRoot
import Definitions.hex_60.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSmulMemMMOfEqLphiUAdd
import Definitions.hex_56.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PowSmulPhiMemMM
import Definitions.hex_3c.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PrimePowSmulDescentPhiMemLatticeOfOrbitBound
import Theorems.hex_86.hex_e3.Thm_GlobalTheory_BK_Hom_onPol_cls
import Theorems.hex_34.hex_0d.Thm_GlobalTheory_BK_coe_Eunit
import Theorems.hex_3a.hex_31.Thm_GlobalTheory_BK_hat_coe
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
omit [NeZero e]
namespace GlobalTheory.BK
theorem _root_.solution {j r b : ℕ} (hb : 0 < b) (hlb : (l : ZMod e) ^ b = 1) (hj : 0 < j)
    (hc : frobPeriod l (-(j : ZMod e)) ≤ r) : e ≤ j * l ^ r := by
  have hl := (Fact.out : l.Prime).two_le
  set c : ZMod e := -(j : ZMod e)
  have hper : Function.IsPeriodicPt (fun x : ZMod e => (l : ZMod e) * x) b c := by
    change (fun x : ZMod e => (l : ZMod e) * x)^[b] c = c
    rw [mul_left_iterate]
    simp [hlb]
  have hpos : 0 < frobPeriod l c := hper.minimalPeriod_pos hb
  have hfix := Function.isPeriodicPt_minimalPeriod (fun x : ZMod e => (l : ZMod e) * x) c
  set ρ := frobPeriod l c with hρ
  have hfix' : (l : ZMod e) ^ ρ * c = c := by
    have := hfix.eq
    rw [mul_left_iterate] at this
    exact this
  have hlρ : 2 ≤ l ^ ρ := le_trans hl (Nat.le_self_pow (by omega) l)
  have hdvd : e ∣ (l ^ ρ - 1) * j := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast [Nat.cast_sub (by omega : 1 ≤ l ^ ρ)]
    have : ((l : ZMod e) ^ ρ - 1) * c = 0 := by rw [sub_mul, hfix', one_mul, sub_self]
    simp only [c] at this
    linear_combination -this
  have h1 := Nat.le_of_dvd (Nat.mul_pos (by omega) hj) hdvd
  calc e ≤ (l ^ ρ - 1) * j := h1
    _ ≤ l ^ ρ * j := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ ≤ l ^ r * j := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hc)
    _ = j * l ^ r := mul_comm _ _
end GlobalTheory.BK
