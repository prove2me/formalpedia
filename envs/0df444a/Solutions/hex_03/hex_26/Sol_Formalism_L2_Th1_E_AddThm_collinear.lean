-- Prove2me | solution 1 for Formalism.L2.Th1.E.AddThm.collinear
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T05:55:22.816738+00:00
-- url     : https://prove2.me/submissions/f14978b3-d208-4158-a499-3c30ac1603d3

import Definitions.hex_dc.hex_5a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementA
import Definitions.hex_de.hex_cf.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_MulStableIntegral
import Definitions.hex_e6.hex_7a.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_ExistsFinitePartOneIdeleSplitCongruenceQuotient
import Theorems.hex_42.hex_00.Thm_Formalism_L2_Th1_E_AddThm_hasDerivAt_P
import Theorems.hex_33.hex_ac.Thm_Formalism_L2_Th1_E_AddThm_notMem_nhds
import Theorems.hex_f7.hex_fb.Thm_Formalism_L2_Th1_E_AddThm_P_sub_ne
import Theorems.hex_23.hex_90.Thm_Formalism_L2_Th1_E_AddThm_P_add
import Theorems.hex_48.hex_f9.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_add
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_a8.hex_86.Thm_Formalism_L2_Th1_F_HalfPeriodDerivative_hasDerivAt_P
import Theorems.hex_9a.hex_3d.Thm_Formalism_L2_Th1_F_PDeriv_hasDerivAt_P
import Theorems.hex_d9.hex_86.Thm_Formalism_L2_Th1_F_pSecond
import Theorems.hex_17.hex_28.Thm_Formalism_L2_Th1_F_zetaAdd
import Theorems.hex_12.hex_94.Thm_Formalism_L2_Th1_F_zetaHasDeriv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace Formalism.L2.Th1.E
namespace AddThm
open Formalism.L2.Th1
section Analytic
variable (L : PeriodPair)
private theorem weierstrassP_addition_identity (a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) (hmab : a - b ∉ L.lattice) :
    -L.weierstrassP (a + b) * (2 * (L.weierstrassP a - L.weierstrassP b)) ^ 2 =
      -L.weierstrassP a * (2 * (L.weierstrassP a - L.weierstrassP b)) ^ 2 +
        ((6 * L.weierstrassP a ^ 2 - L.g₂ / 2) * (2 * (L.weierstrassP a - L.weierstrassP b))
          - (L.derivWeierstrassP a - L.derivWeierstrassP b) * (2 * L.derivWeierstrassP a)) := by
  have hne : L.weierstrassP a - L.weierstrassP b ≠ 0 := P_sub_ne L a b ha hb hab hmab
  have hD : 2 * (L.weierstrassP a - L.weierstrassP b) ≠ 0 := mul_ne_zero two_ne_zero hne
  have h2 : ∀ᶠ u in nhds a, u + b ∉ L.lattice :=
    ((continuous_add_right b).tendsto a).eventually (notMem_nhds L (a + b) hab)
  have h3 : ∀ᶠ u in nhds a, u - b ∉ L.lattice :=
    ((continuous_sub_right b).tendsto a).eventually (notMem_nhds L (a - b) hmab)
  have hev : (fun u => Formalism.L2.Th1.F.wZeta L (u + b)) =ᶠ[nhds a]
      (fun u => Formalism.L2.Th1.F.wZeta L u + Formalism.L2.Th1.F.wZeta L b
        + (L.derivWeierstrassP u - L.derivWeierstrassP b) / (2 * (L.weierstrassP u - L.weierstrassP b))) := by
    filter_upwards [notMem_nhds L a ha, h2, h3] with u hu1 hu2 hu3
    exact Formalism.L2.Th1.F.zetaAdd L u b hu1 hb hu2 hu3
  have hL := (Formalism.L2.Th1.F.zetaHasDeriv L (a + b) hab).comp_add_const a b
  have hR := ((Formalism.L2.Th1.F.zetaHasDeriv L a ha).add_const (Formalism.L2.Th1.F.wZeta L b)).add
    (((Formalism.L2.Th1.F.pSecond L a ha).sub_const (L.derivWeierstrassP b)).div
      (((hasDerivAt_P L a ha).sub_const (L.weierstrassP b)).const_mul 2) hD)
  have hu := hL.unique (hR.congr_of_eventuallyEq hev)
  have hD2 : (2 * (L.weierstrassP a - L.weierstrassP b)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hm2 := congrArg (· * (2 * (L.weierstrassP a - L.weierstrassP b)) ^ 2) hu
  simp only [add_mul, div_mul_cancel₀ _ hD2] at hm2
  linear_combination hm2
end Analytic
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l])
end AddThm
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l])
section Law
variable [DecidableEq ℂ_[l]]
end Law
end Formalism.L2.Th1.E
end
end

set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.E.AddThm
open Formalism.L2.Th1
variable (L : PeriodPair)
namespace Formalism.L2.Th1.E.AddThm
theorem _root_.solution (z w : ℂ) (hz : z ∉ L.lattice) (hw : w ∉ L.lattice) (hp : z + w ∉ L.lattice) :
    (L.weierstrassP z - L.weierstrassP w) * L.derivWeierstrassP (z + w) =
      -((L.derivWeierstrassP z - L.derivWeierstrassP w) * (L.weierstrassP (z + w) - L.weierstrassP z)
        + L.derivWeierstrassP z * (L.weierstrassP z - L.weierstrassP w)) := by
  by_cases hm : z - w ∈ L.lattice
  · have hwz : w = z + -(z - w) := by ring
    have hx : L.weierstrassP w = L.weierstrassP z := by
      rw [hwz]; exact L.weierstrassP_add_coe z ⟨-(z - w), L.lattice.neg_mem hm⟩
    have hy : L.derivWeierstrassP w = L.derivWeierstrassP z := by
      rw [hwz]; exact L.derivWeierstrassP_add_coe z ⟨-(z - w), L.lattice.neg_mem hm⟩
    rw [hx, hy]; ring
  have hne := P_sub_ne L z w hz hw hp hm
  have hf := ((Formalism.L2.Th1.F.pSecond L z hz).sub_const (L.derivWeierstrassP w)).div
    ((hasDerivAt_P L z hz).sub_const (L.weierstrassP w)) hne
  have hg := (((hf.mul hf).div_const 4).sub (hasDerivAt_P L z hz)).sub_const (L.weierstrassP w)
  have h2 : ∀ᶠ u in nhds z, u + w ∉ L.lattice :=
    ((continuous_add_right w).tendsto z).eventually (notMem_nhds L (z + w) hp)
  have h3 : ∀ᶠ u in nhds z, u - w ∉ L.lattice :=
    ((continuous_sub_right w).tendsto z).eventually (notMem_nhds L (z - w) hm)
  have hev : (fun u => L.weierstrassP (u + w)) =ᶠ[nhds z]
      (fun u => (L.derivWeierstrassP u - L.derivWeierstrassP w) / (L.weierstrassP u - L.weierstrassP w) *
        ((L.derivWeierstrassP u - L.derivWeierstrassP w) / (L.weierstrassP u - L.weierstrassP w)) / 4 - L.weierstrassP u - L.weierstrassP w) := by
    filter_upwards [notMem_nhds L z hz, h2, h3] with u hu1 hu2 hu3
    rw [P_add L u w hu1 hw hu2 hu3]
    ring
  have hu := ((hasDerivAt_P L (z + w) hp).comp_add_const z w).unique (hg.congr_of_eventuallyEq hev)
  beta_reduce at hu
  simp only [Pi.div_apply, Pi.mul_apply, Pi.sub_apply] at hu
  have hF : (L.derivWeierstrassP z - L.derivWeierstrassP w) / (L.weierstrassP z - L.weierstrassP w) * (L.weierstrassP z - L.weierstrassP w) = L.derivWeierstrassP z - L.derivWeierstrassP w := div_mul_cancel₀ _ hne
  have hFz : ((6 * L.weierstrassP z ^ 2 - L.g₂ / 2) * (L.weierstrassP z - L.weierstrassP w) - (L.derivWeierstrassP z - L.derivWeierstrassP w) * L.derivWeierstrassP z) / (L.weierstrassP z - L.weierstrassP w) ^ 2 * (L.weierstrassP z - L.weierstrassP w) ^ 2 = (6 * L.weierstrassP z ^ 2 - L.g₂ / 2) * (L.weierstrassP z - L.weierstrassP w) - (L.derivWeierstrassP z - L.derivWeierstrassP w) * L.derivWeierstrassP z :=
    div_mul_cancel₀ _ (pow_ne_zero 2 hne)
  have E1 := weierstrassP_addition_identity L z w hz hw hp hm
  have hFz2 : ((6 * L.weierstrassP z ^ 2 - L.g₂ / 2) * (L.weierstrassP z - L.weierstrassP w) - (L.derivWeierstrassP z - L.derivWeierstrassP w) * L.derivWeierstrassP z) / (L.weierstrassP z - L.weierstrassP w) ^ 2 = 2 * (L.weierstrassP z - L.weierstrassP (z + w)) :=
    mul_right_cancel₀ (pow_ne_zero 2 hne) (by linear_combination hFz - (1 / 2 : ℂ) * E1)
  linear_combination (L.weierstrassP z - L.weierstrassP w) * hu + (((6 * L.weierstrassP z ^ 2 - L.g₂ / 2) * (L.weierstrassP z - L.weierstrassP w) - (L.derivWeierstrassP z - L.derivWeierstrassP w) * L.derivWeierstrassP z) / (L.weierstrassP z - L.weierstrassP w) ^ 2 / 2) * hF + ((L.derivWeierstrassP z - L.derivWeierstrassP w) / 2) * hFz2
end Formalism.L2.Th1.E.AddThm
