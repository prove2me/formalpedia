-- Prove2me | solution 1 for Formalism.L2.Col.ciXiUnitG.unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T23:39:24.286716+00:00
-- url     : https://prove2.me/submissions/b0c48d7a-68b6-4611-b83b-8d6dfad46baa

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_f8.hex_ab.Def_Formalism_LocalToGlobal_Columns_NonDeg
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_18.hex_a3.Def_Formalism_LocalToGlobal_Columns_AtTOwedC
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Theorems.hex_0e.hex_fd.Thm_P2M_Formalism_L2_Col_intAt_of_redP_ne_zero__cdf60ef3f70a
import Theorems.hex_53.hex_19.Thm_Formalism_L2_Col_owedC_intCast_eq_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X}
variable {R : Ranks} (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
namespace ciXiUnitG
theorem _root_.solution (hPr : Pr.Ok) {xi0 : X.E} (h : ciXiUnitG Pr xi0) (w : HeightOneSpectrum (𝓞 X.E)) (hw : w ∈ Pr.vGs) :
    IntAt w xi0 ∧ redP w xi0 ≠ 0 := by
  obtain ⟨i, hi⟩ := ciVGs_cases hw
  obtain ⟨b, hb, hbw⟩ := h i
  have hne : redP w xi0 ≠ 0 := by
    rw [hbw w hi]
    intro h0
    have h1 := (owedC_intCast_eq_iff (A := 𝓞 X.E ⧸ w.asIdeal) (ciQOf_prime hPr hw) (ciCard w) b 0).1 (by rw [h0, Int.cast_zero])
    rw [sub_zero, ciQOf_eq hPr hi] at h1
    exact hb h1
  exact ⟨intAt_of_redP_ne_zero₂ hne, hne⟩
end ciXiUnitG
end Formalism.L2.Col
