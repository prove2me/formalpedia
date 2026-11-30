-- Prove2me | solution 1 for GlobalTheory.Honda.HeightTwo.pow_le_norm_natCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:52:48.968046+00:00
-- url     : https://prove2.me/submissions/bed4732d-fe2b-4ed9-aae7-8165710e07de

import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_0e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeightTwoHondaTypeFirstCoeffNormEqOne
import Theorems.hex_60.hex_94.Thm_GlobalTheory_Honda_HeightTwo_norm_natCast_coprime_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.HeightTwo
variable {K : Type} [NormedField K] [IsUltrametricDist K]
namespace GlobalTheory.Honda.HeightTwo
theorem _root_.solution (l : ℕ) (hp : l.Prime) (hl1 : ‖(l : K)‖ < 1) (k : ℕ) (hk : 1 ≤ k) :
    ‖(l : K)‖ ^ (k - 1) ≤ ‖(k : K)‖ := by
  obtain ⟨v, u, hu, hkv⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) l hp.one_lt.ne'
  have hu0 : u ≠ 0 := by rintro rfl; exact hu (dvd_zero l)
  have hvk : v ≤ k - 1 := by
    have h1 : v < l ^ v := Nat.lt_pow_self hp.one_lt
    have h2 : l ^ v ≤ k := by rw [hkv]; exact Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero hu0)
    omega
  have hn : ‖(k : K)‖ = ‖(l : K)‖ ^ v := by
    rw [hkv]; push_cast
    rw [norm_mul, norm_pow, norm_natCast_coprime_eq_one l u hp hl1 hu, mul_one]
  rw [hn]
  exact pow_le_pow_of_le_one (norm_nonneg _) hl1.le hvk
end GlobalTheory.Honda.HeightTwo
