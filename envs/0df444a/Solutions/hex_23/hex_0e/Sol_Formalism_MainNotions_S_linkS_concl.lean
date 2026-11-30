-- Prove2me | solution 1 for Formalism.MainNotions.S.linkS_concl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:22:04.329212+00:00
-- url     : https://prove2.me/submissions/ad27fde1-85b3-4e05-b144-ab841fdfa55f

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_0d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeSCSCl
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_c8.hex_aa.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ResidualIrreducibilityFormsEquivalent
import Definitions.hex_d6.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_JointEvBounds
import Definitions.hex_6c.hex_a9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AbsoluteAmplitudeSecondOfSource
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_51.hex_40.Def_Formalism_SharpRestriction_CuspSpanNormBounds_StandingHypothesesHoldFamily
import Theorems.hex_65.hex_d4.Thm_Formalism_MainNotions_S_diag_unproj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S
open Formalism.BasicNotions Formalism.MainNotions
variable {D : D7} (L : SizeData₂ D)
namespace Formalism.MainNotions.S
theorem _root_.solution (C0 C' Cl Cg cb Cu cT CT c7 : ℝ) (h1 : 1 ≤ C0)
    (hh : AdmissibleBoundsFromSource.hyp D L C0 C' Cl Cg cb Cu cT CT) (h76 : AdmissibleBoundsFromSource.Conclusion1 D L)
    (hc : FrobeniusProjectedBounds.adm7 D L C' Cl Cg cb Cu cT CT C0 c7) :
    (∀ u u', u ≠ u' → L.hsSq u u' ≤
      (1 + L.sc.b ^ (-(6 : ℝ))) * (D.duS u : ℝ) * (D.duS u' : ℝ) / D.what₂.Dstar) ∧
    (∀ u, hsDiagFull D u ≤ FrobeniusProjectedBounds.eF D C0 * (D.duS u : ℝ)) ∧
    (D.what₂.Dall : ℝ) ≤
      (1 + Real.exp (-(c7 * (D.R.r : ℝ) * (D.R.f : ℝ) * Real.log (D.R.r : ℝ)))) * D.what₂.Dstar := by
  have hH : FrobeniusProjectedBounds.Hyp D L C' Cl Cg cb Cu cT CT C0 := ⟨hh.2.1, hh.1, h1⟩
  refine ⟨fun u u' huu => ?_, fun u => ?_, ?_⟩
  · have ha := h76.1 u u' huu
    have hb := h76.2.2.1 u u' huu
    rw [ha, sub_zero] at hb
    exact hb
  · exact diag_unproj L C0 C' Cl Cg cb Cu cT CT hh h76 u
  · have := abs_le.1 (hc hH)
    have h2 := this.2
    unfold FrobeniusProjectedBounds.Dall FrobeniusProjectedBounds.Dst FrobeniusProjectedBounds.nR FrobeniusProjectedBounds.fR at h2
    linarith
end Formalism.MainNotions.S
