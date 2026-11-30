-- Prove2me | solution 1 for PI.PoleLengthCount.hasse_sfr_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:41:54.759407+00:00
-- url     : https://prove2.me/submissions/77b48562-76da-48c2-ac14-9f58ce573086

import Definitions.hex_0f.hex_37.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_YmDerivSt
import Definitions.hex_8b.hex_8c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BaseLengthBound_TaylorRep
import Definitions.hex_09.hex_3f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PoleLengthBound_YmDeriv
import Theorems.hex_6d.hex_24.Thm_PI_PoleLengthCount_hasse_sfr
import Theorems.hex_fb.hex_70.Thm_PI_PoleLengthCount_bcol_apply
import Theorems.hex_cd.hex_a3.Thm_PI_PoleLengthCount_bcol_noRow0
import Theorems.hex_0c.hex_09.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_sec_eq_zero
import Theorems.hex_fb.hex_1b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_single
import Theorems.hex_d5.hex_ed.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdRp_sec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module Formalism.MainNotions.Gaps.EtaleWeightGaps Finset.HasAntidiagonal
open PI PI.PoleLengthCount
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable {X : PJ D B P j} {ka wL wF : WeightFamilies.Wt D j}
namespace PI.PoleLengthCount
theorem _root_.solution (G : GlobalFamilyData X ka wL wF) (la : HeightOneSpectrum (𝓞 B.KO)) (jj : Fin G.N)
    (α : Fin (WeightFamilies.dimY D j) → ℕ) (l : Fin (WeightFamilies.dimY D j)) {c : Idx D j G.N →₀ ℕ}
    (hc : ∀ p, c p ≤ PoleLengthBounds.bcol jj α p) (h0 : c ≠ 0) (he : c ≠ Finsupp.single (l.succ, jj) 1) :
    hasse X la G.w c ((sfr X la G.w l.succ : ↥(Frac0 X la G.w)) : Lw X la G.w) = 0 := by
  have hn : NoRow0 c := fun k => by
    have := hc (0, k)
    rw [bcol_noRow0 jj α k] at this
    omega
  rw [hasse_sfr X la G.w hn]
  by_cases h1 : ∃ p, c = Finsupp.single p 1
  · obtain ⟨p, rfl⟩ := h1
    rw [hasseRp_single, pdRp_sec]
    by_cases hp : p.1 = l.succ
    · exfalso
      have hp2 : p.2 = jj := by
        by_contra hne
        have := hc p
        rw [Finsupp.single_eq_same, bcol_apply, if_neg hne] at this
        omega
      exact he (by rw [show p = (l.succ, jj) from Prod.ext hp hp2])
    · rw [if_neg hp, map_zero, zero_mul]
  · push Not at h1
    rw [hasseRp_sec_eq_zero X la G.w h0 h1, map_zero, zero_mul]
end PI.PoleLengthCount
