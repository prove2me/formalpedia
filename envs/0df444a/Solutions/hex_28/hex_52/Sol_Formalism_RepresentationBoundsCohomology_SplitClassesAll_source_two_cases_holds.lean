-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.SplitClassesAll.source_two_cases_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:04:09.392374+00:00
-- url     : https://prove2.me/submissions/af0956b7-3b2e-4b13-b107-df3df574d434

import Definitions.hex_29.hex_33.Def_Formalism_WachLatticeTwists_SplitClassesAll_SourceTwoCasesOrSubfield
import Definitions.hex_7c.hex_69.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_SrcNO
import Definitions.hex_57.hex_da.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_LiftCaseAHerrSources
import Definitions.hex_af.hex_c9.Def_Formalism_WachLatticeTwists_SplitClassesAll_SplitClassesProofs_SourceCaseBSpecialHolds
import Theorems.hex_c4.hex_b5.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_srcNA
import Theorems.hex_1a.hex_e4.Thm_Formalism_RepresentationBoundsCohomology_SplitClassesAll_srcNB


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.SplitClassesAll
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2 Formalism.RepresentationBoundsCohomology.JL Formalism.RepresentationBoundsCohomology.JN
namespace Formalism.RepresentationBoundsCohomology.SplitClassesAll
theorem _root_.solution : SourceTwoCases := by
  intro ℓ _ H₁ H₂ _ _ _ _ Hf₁ Hf₂ g e hS
  rcases hS with hB | hA | ⟨K₁, K₂, i1, i2, i3, i4, Kf₁, Kf₂, h, res₂, cor₁, cor₂, n, E, k1, k2, k3, k4, k5, k6, k7⟩
  · exact Or.inl (srcNB ℓ H₁ H₂ Hf₁ Hf₂ g e hB)
  · exact Or.inr (Or.inl (srcNA ℓ H₁ H₂ Hf₁ Hf₂ g e hA))
  · exact Or.inr (Or.inr ⟨K₁, K₂, i1, i2, i3, i4, Kf₁, Kf₂, h, res₂, cor₁, cor₂, n, E, k1, k2, k3, k4, k5,
      k6.imp (srcNB ℓ K₁ K₂ Kf₁ Kf₂ h E) (srcNA ℓ K₁ K₂ Kf₁ Kf₂ h E), k7⟩)
end Formalism.RepresentationBoundsCohomology.SplitClassesAll
