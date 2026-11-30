-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.St.orbit_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:09:45.505301+00:00
-- url     : https://prove2.me/submissions/5969559b-1642-49d8-8ee3-ad2b84dd5167

import Definitions.hex_d3.hex_f6.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_Conclusion1OfGainBoundAll
import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_57.hex_36.Def_Development_AutomorphicArithmetic_OrbitLabellings_EvenAddOrderOfHPOfPowLe
import Definitions.hex_00.hex_c7.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PartnerCountOfCentral
import Theorems.hex_41.hex_1d.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_delta1_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.St
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.St
theorem _root_.solution (X : Inst D L) {K : Consts} {C31 C bo : ℝ} (A1 : adm1 D L X C31) (hC31 : 0 < C31)
    (Nn : NumStar D L K C31 C bo) {p : ℕ} (hcand : Cand D L K p) {t0 : HH D} (ht0 : t0 ∈ goodReps X p) :
    (1 : ℝ) ≤ (Nv X p t0 : ℝ) ∧
    (addOrderOf (hP D p) : ℝ) * L.sc.delta1 ≤ (Nv X p t0 : ℝ) * (C31 * Real.log L.sc.x) ∧
    (addOrderOf (hP D p) : ℝ) ≤ (Nv X p t0 : ℝ) * (C31 * Real.log L.sc.x / L.sc.delta1) := by
  classical
  obtain ⟨hp, hX, hc, hord, _⟩ := hcand
  have h3 : 3 * Gp L.sc ≤ addOrderOf (hP D p) := by exact_mod_cast le_trans Nn.h3G hord
  obtain ⟨hr, hg⟩ := Finset.mem_filter.1 ht0
  have h := (A1 p hp hc hord Nn.hL2 h3 t0 hr hg).1.1
  have hpos : 0 < C31 * Real.log L.sc.x := mul_pos hC31 (by have := Nn.hlx; linarith)
  have hδ := sc_delta1_pos L.sc
  rw [div_le_iff₀ hpos] at h
  have hn1 : (1 : ℝ) ≤ (addOrderOf (hP D p) : ℝ) := by exact_mod_cast addOrderOf_pos (hP D p)
  have hN0 : 0 < (Nv X p t0 : ℝ) := by
    by_contra hcon
    have h0 : (Nv X p t0 : ℝ) ≤ 0 := not_lt.1 hcon
    have h1 : (Nv X p t0 : ℝ) * (C31 * Real.log L.sc.x) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h0 hpos.le
    have h2 : 0 < (addOrderOf (hP D p) : ℝ) * L.sc.delta1 := mul_pos (by linarith) hδ
    linarith
  refine ⟨?_, h, ?_⟩
  · have : 0 < Nv X p t0 := by exact_mod_cast hN0
    exact_mod_cast this
  · rw [← mul_div_assoc, le_div_iff₀ hδ]
    exact h
end Formalism.MainNotions.AuxBlock8.Pf.St
