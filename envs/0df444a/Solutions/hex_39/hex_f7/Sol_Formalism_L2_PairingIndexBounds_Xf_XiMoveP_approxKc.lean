-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Xf.XiMoveP.approxKc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T23:03:49.834114+00:00
-- url     : https://prove2.me/submissions/929a34d6-558f-4cb2-af68-af9e103139aa

import Definitions.hex_02.hex_3f.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_TestVectorMemSchwartzBruhat
import Definitions.hex_e7.hex_df.Def_Formalism_LocalToGlobal_PairingIndexBounds_LatticeNormPowers_CloseUnitNorms_XiMove
import Theorems.hex_d5.hex_c0.Thm_P2M_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_norm_add_le__5b9eb0b7d81f
import Theorems.hex_93.hex_c5.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_locInt
import Theorems.hex_56.hex_02.Thm_Formalism_L2_PairingIndexBounds_Xf_XiMoveP_approxO
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_2c.hex_6c.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_int_le_one
import Theorems.hex_8b.hex_cb.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_nat_coprime
import Theorems.hex_bf.hex_a1.Thm_Formalism_L2_PairingIndexBounds_Xf_XiOneP_normC_p_pow
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Xf Formalism.L2.PairingIndexBounds.Xf.XiMoveP
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.L2.PairingIndexBounds.Xf.XiOneP
variable (D : D7) {p : ℕ} [hp : Fact p.Prime] (lam : Qbar →+* ℂ_[p])
namespace Formalism.L2.PairingIndexBounds.Xf.XiMoveP
theorem _root_.solution {n : ℕ} {ε : 𝓞 D.host.K} (hId : IsIdem D lam (2 * n + 2) ε) (a : D.host.K)
    (ha : Ip D lam a) : ∃ m : Fin (p ^ n), ‖tKc D lam a - ((m : ℕ) : ℂ_[p])‖ ≤ (p : ℝ) ^ (-(n : ℤ)) := by
  obtain ⟨s, hs, u, hu⟩ := locInt D lam a ha
  obtain ⟨c0, hc0⟩ := approxO D lam hId u
  have hcop : IsCoprime (s : ℤ) ((p ^ n : ℕ) : ℤ) := Nat.isCoprime_iff_coprime.mpr (hs.pow_right n)
  obtain ⟨x, y, hxy⟩ := hcop
  have hpn : (0 : ℤ) < (p ^ n : ℕ) := by exact_mod_cast pow_pos hp.out.pos n
  set m : ℤ := (c0 * x) % ((p ^ n : ℕ) : ℤ) with hm
  have hm0 : 0 ≤ m := Int.emod_nonneg _ hpn.ne'
  have hm1 : m < (p ^ n : ℕ) := Int.emod_lt_of_pos _ hpn
  refine ⟨⟨m.toNat, by omega⟩, ?_⟩
  have hcast : ((m.toNat : ℕ) : ℂ_[p]) = (m : ℂ_[p]) := by
    have : (((m.toNat : ℕ) : ℤ) : ℂ_[p]) = (m : ℂ_[p]) := by rw [Int.toNat_of_nonneg hm0]
    rw [← this, Int.cast_natCast]
  show ‖tKc D lam a - ((m.toNat : ℕ) : ℂ_[p])‖ ≤ _
  rw [hcast]
  have hq : ((p ^ n : ℕ) : ℤ) ∣ c0 * x - m :=
    ⟨c0 * x / ((p ^ n : ℕ) : ℤ), by
      have := Int.mul_ediv_add_emod (c0 * x) ((p ^ n : ℕ) : ℤ)
      rw [hm]; linarith⟩
  obtain ⟨q, hq⟩ := hq
  have hs1 := normC_nat_coprime (p := p) hs
  have hxyC : (x : ℂ_[p]) * s + (y : ℂ_[p]) * (p : ℂ_[p]) ^ n = 1 := by exact_mod_cast hxy
  have hqC : (c0 : ℂ_[p]) * x - m = (p : ℂ_[p]) ^ n * q := by exact_mod_cast hq
  have huC : (s : ℂ_[p]) * tKc D lam a = tKc D lam (u : D.host.K) := by
    rw [← hu, map_mul, map_natCast]
  have key : (s : ℂ_[p]) * (tKc D lam a - m) =
      (tKc D lam (u : D.host.K) - c0) + (p : ℂ_[p]) ^ n * ((c0 : ℂ_[p]) * y + s * q) := by
    linear_combination huC - (c0 : ℂ_[p]) * hxyC + (s : ℂ_[p]) * hqC
  have h3 := congrArg norm key
  rw [norm_mul, hs1, one_mul] at h3
  rw [h3]
  refine norm_add_le' hc0 ?_
  rw [norm_mul, normC_p_pow]
  have : ‖(c0 : ℂ_[p]) * y + s * q‖ ≤ 1 := by
    have e : (c0 : ℂ_[p]) * y + s * q = ((c0 * y + s * q : ℤ) : ℂ_[p]) := by push_cast; ring
    rw [e]; exact normC_int_le_one _
  calc _ ≤ (p : ℝ) ^ (-(n : ℤ)) * 1 := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := mul_one _
end Formalism.L2.PairingIndexBounds.Xf.XiMoveP
