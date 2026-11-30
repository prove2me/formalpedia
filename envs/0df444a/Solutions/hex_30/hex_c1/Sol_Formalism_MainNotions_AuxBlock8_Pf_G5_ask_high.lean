-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.ask_high
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:19:52.560651+00:00
-- url     : https://prove2.me/submissions/fb48bc43-09c4-45c0-8364-39eea563bc2b

import Definitions.hex_85.hex_8f.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeSums
import Definitions.hex_08.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SummableAndTsumLeTwoMulDivOfLeDivPow
import Theorems.hex_0a.hex_d3.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_b__pos_afa576e3d5e1
import Theorems.hex_52.hex_93.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_sc_w___pos_019f657605b7
import Theorems.hex_70.hex_b0.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_n_pos
import Theorems.hex_55.hex_2a.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Sc_facts
import Theorems.hex_fd.hex_55.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_fillG_ge
import Theorems.hex_5a.hex_8d.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_thW_bounds
import Theorems.hex_6a.hex_ca.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_inWin_le
import Theorems.hex_32.hex_62.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_X___eq_8473c541636f
import Theorems.hex_42.hex_e2.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_thS_bounds
import Theorems.hex_55.hex_b8.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_thS_key
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
private lemma scale_a_pos' (s : Scale) : 0 < s.a := by
  unfold Scale.a Scale.b
  exact mul_pos (by linarith [s.one_lt_alt]) (Real.exp_pos _)
private lemma scale_b_pos (s : Scale) : 0 < s.b := by
  unfold Scale.b
  exact Real.exp_pos _
private lemma scale_w_double_prime_le_b_prime_div_x_of_one_le (s : Scale) (n : ℕ) (hn : 1 ≤ n) : s.w'' n ≤ s.b' / s.x := by
  have hx : 0 < s.x := by linarith [s.one_lt_alt]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  unfold Scale.w''
  rw [← div_div]
  exact div_le_self (div_nonneg (sc_b'_pos s).le hx.le) hn'
private lemma scale_b_prime_div_x_le_b (s : Scale) : s.b' / s.x ≤ s.b := by
  have hx : 0 < s.x := by linarith [s.one_lt_alt]
  have hX : 1 ≤ s.X' := by
    unfold Scale.X'
    exact Real.one_le_exp (Real.rpow_nonneg hx.le _)
  have hX0 : s.X' ≠ 0 := (lt_of_lt_of_le one_pos hX).ne'
  have hb := scale_b_pos s
  have h : s.b' / s.x = s.b / s.X' := by
    unfold Scale.b' Scale.a
    field_simp <;> ring
  rw [h]
  exact div_le_self hb.le hX
private lemma scale_b_le_a (s : Scale) : s.b ≤ s.a := by
  have hb := scale_b_pos s
  have h := mul_pos (sub_pos.mpr s.one_lt_alt) hb
  unfold Scale.a
  nlinarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
end
end

set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) {a b : HH D → ℤ} (h : InWin L a b) (p : ℕ)
    (hpX : L.sc.X'' D.R.n < (p : ℝ)) (j : ℕ) (hj : j ∈ SizeData₂.lifts D) (s : HH D) (hs : s ∈ D.host.TT) :
    askG X a b p j s ≤
      if (p : ℝ) < L.sc.X'' D.R.n * (1 + thS L) then thW D L.sc * L.sc.w'' D.R.n + L.Sc else 0 := by
  obtain ⟨hS100, hS5⟩ := Sc_facts P
  have hn := n_pos D
  have hW : 0 < L.sc.w'' D.R.n := sc_w''_pos L.sc D.R.n hn
  have hθ := thW_bounds D L.sc
  have hkey := thS_key P
  have hapos := scale_a_pos' L.sc
  have hXa := X''_eq L.sc D.R.n hn
  have hX : 0 < L.sc.X'' D.R.n := by
    unfold Scale.X''
    exact div_pos hapos hW
  have hX1 : 1 ≤ L.sc.X'' D.R.n := by
    have h1 := scale_w_double_prime_le_b_prime_div_x_of_one_le L.sc D.R.n hn
    have h2 := scale_b_prime_div_x_le_b L.sc
    have h3 := scale_b_le_a L.sc
    unfold Scale.X''
    rw [le_div_iff₀ hW]
    linarith
  have hp : (0 : ℝ) < p := lt_trans hX hpX
  have hp2 : (2 : ℝ) ≤ p := by
    have h1 : (1 : ℝ) < p := lt_of_le_of_lt hX1 hpX
    have h2 : 1 < p := by exact_mod_cast h1
    have h3 : 2 ≤ p := by omega
    exact_mod_cast h3
  have hbT : ∀ t ∈ D.host.TT, L.sc.b' ≤ (b t : ℝ) := fun t ht => (h t ht).2.2
  have hfG : ∀ z, L.sc.w'' D.R.n - L.Sc ≤ fillG X b j z := fun z => fillG_ge P X b hbT j hj z
  have haw := inWin_le h hs
  have has0 : 0 ≤ (a s : ℝ) := by linarith [(h s hs).1]
  have hap0 : (a s : ℝ) ≤ L.sc.w'' D.R.n * (1 + thW D L.sc) * p := by
    have hc : 0 < L.sc.w'' D.R.n * (1 + thW D L.sc) := mul_pos hW (by linarith [hθ.1])
    have h1 := mul_lt_mul_of_pos_left hpX hc
    calc (a s : ℝ) ≤ L.sc.a * (1 + thW D L.sc) := haw
      _ = L.sc.w'' D.R.n * (1 + thW D L.sc) * L.sc.X'' D.R.n := by rw [← hXa]; ring
      _ ≤ L.sc.w'' D.R.n * (1 + thW D L.sc) * p := h1.le
  have hsingle : ∀ e : ℕ, e ≠ 1 → (if Odd e then max 0 ((a s : ℝ) / (p : ℝ) ^ e -
      fillG X b j (partner D p s e)) else 0) = 0 := by
    intro e he
    split_ifs with ho
    · refine le_antisymm ?_ (le_max_left _ _)
      apply max_le le_rfl
      have he3 : 3 ≤ e := by
        obtain ⟨m, hm⟩ := ho
        omega
      have hpe : (p : ℝ) ^ 3 ≤ (p : ℝ) ^ e := pow_le_pow_right₀ (by linarith) he3
      have hp3 : 4 * (p : ℝ) ≤ (p : ℝ) ^ 3 := by
        nlinarith [mul_nonneg (mul_nonneg hp.le (by linarith : (0 : ℝ) ≤ p - 2))
          (by linarith : (0 : ℝ) ≤ p + 2)]
      have hwp := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hθ.2 hW.le) hp.le
      have hle : (a s : ℝ) ≤ (L.sc.w'' D.R.n - L.Sc) * (p : ℝ) ^ e := by
        calc (a s : ℝ) ≤ L.sc.w'' D.R.n * (1 + thW D L.sc) * p := hap0
          _ ≤ (4 / 5 * L.sc.w'' D.R.n) * (4 * p) := by nlinarith [mul_pos hW hp]
          _ ≤ (L.sc.w'' D.R.n - L.Sc) * (p : ℝ) ^ e :=
            mul_le_mul (by linarith) (by linarith) (by positivity) (by linarith)
      have h2 : (a s : ℝ) / (p : ℝ) ^ e ≤ L.sc.w'' D.R.n - L.Sc := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      linarith [hfG (partner D p s e)]
    · rfl
  unfold askG
  rw [tsum_eq_single 1 hsingle, if_pos odd_one, pow_one]
  split_ifs with hlt
  · apply max_le (add_nonneg (mul_nonneg hθ.1.le hW.le) (by linarith))
    have h2 : (a s : ℝ) / p ≤ L.sc.w'' D.R.n * (1 + thW D L.sc) := by
      rw [div_le_iff₀ hp]
      exact hap0
    linarith [hfG (partner D p s 1)]
  · push_neg at hlt
    apply max_le le_rfl
    have hθS := thS_bounds P
    have h1 : (a s : ℝ) ≤ (L.sc.w'' D.R.n - L.Sc) * p := by
      calc (a s : ℝ) ≤ L.sc.a * (1 + thW D L.sc) := haw
        _ = L.sc.X'' D.R.n * (L.sc.w'' D.R.n * (1 + thW D L.sc)) := by rw [← hXa]; ring
        _ ≤ L.sc.X'' D.R.n * ((L.sc.w'' D.R.n - L.Sc) * (1 + thS L)) :=
          mul_le_mul_of_nonneg_left hkey hX.le
        _ = (L.sc.w'' D.R.n - L.Sc) * (L.sc.X'' D.R.n * (1 + thS L)) := by ring
        _ ≤ (L.sc.w'' D.R.n - L.Sc) * p := mul_le_mul_of_nonneg_left hlt (by linarith)
    have h2 : (a s : ℝ) / p ≤ L.sc.w'' D.R.n - L.Sc := by
      rw [div_le_iff₀ hp]
      linarith
    linarith [hfG (partner D p s 1)]
end Formalism.MainNotions.AuxBlock8.Pf.G5
