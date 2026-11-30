-- Prove2me | solution 1 for GlobalTheory.Survey.PiTwistNegation.halfEX_iff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:16:55.191406+00:00
-- url     : https://prove2.me/submissions/2c3dedc6-1da9-4642-a6e6-976586dae83a

import Mathlib
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_PiTwistNegation
import Theorems.hex_94.hex_7a.Thm_GlobalTheory_Survey_PiTwistNegation_halfI_ne_top
import Theorems.hex_b1.hex_eb.Thm_Formalism_L2_Pj_Mb_eq
import Theorems.hex_d0.hex_0b.Thm_Formalism_L2_Pj_PiHalf_coprime
import Theorems.hex_c0.hex_62.Thm_Formalism_L2_Pj_barE_barE
import Theorems.hex_de.hex_b6.Thm_Formalism_L2_Pj_bar_core
import Theorems.hex_77.hex_7b.Thm_Formalism_L2_Pj_piOf_eq_bar_iff
import Theorems.hex_da.hex_9d.Thm_Formalism_L2_Pj_span_bar_piOf
import Theorems.hex_b7.hex_18.Thm_Formalism_L2_Pj_span_piOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Survey GlobalTheory.Survey.PiTwistNegation
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {D : D7}
namespace GlobalTheory.Survey.PiTwistNegation
theorem _root_.solution (T : Core D) (h : LawsM T) (X : ErrX D) :
    HalfEX T X ↔ ∀ i, T.Q.l.Mb ≤ Ideal.span {barE D (X.piG i)} := by
  have hle : ∀ i, T.Q.l.Mb ≤ halfI T i := by
    intro i
    rw [Mb_eq T h]
    fin_cases i
    · exact Ideal.mul_le_left
    · exact Ideal.mul_le_right
  refine forall_congr' fun i => ⟨fun hb => ?_, fun hM => ?_⟩
  · rw [← (piOf_eq_bar_iff T h X i).2 hb, span_piOf T h]; exact hle i
  · by_contra hb
    have hp : piOf T X i = X.piG i := by
      classical
      unfold piOf; rw [if_neg hb]

    have h1 : T.Q.l.Mb.map (T.Q.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) ≤ Ideal.span {barE D (X.piG i)} := by
      rw [← hp, ← bar_core T, span_bar_piOf T h]; exact Ideal.map_mono (hle i)
    have ht : Ideal.span {barE D (X.piG i)} = ⊤ := by
      rw [eq_top_iff, ← T.Q.l.coprime]; exact sup_le hM h1
    have hu : IsUnit (X.piG i) := by
      have := (Ideal.span_singleton_eq_top.1 ht).map (barE D)
      rwa [barE_barE] at this
    apply halfI_ne_top T i
    rw [← span_piOf T h X i, hp, Ideal.span_singleton_eq_top]; exact hu
end GlobalTheory.Survey.PiTwistNegation
