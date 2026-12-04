-- Prove2me | solution 1 for Formalism.IndefR.Eqv.gf_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:16.984743+00:00
-- url     : https://prove2.me/submissions/9d3ea454-055f-4a8f-8a82-83a05d8e24e9

import Definitions.hex_31.hex_01.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodInst
import Definitions.hex_bd.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_PeterssonNormOfUpLift
import Definitions.hex_77.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GinfCSecondCountable
import Definitions.hex_e2.hex_bc.Def_Formalism_LocalToGlobal_IndefiniteReal_HaarTransfer_UnimodP
import Definitions.hex_ac.hex_d7.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_UJUnimod
import Definitions.hex_25.hex_12.Def_Formalism_PeriodIntegrals_ExplicitFormulaCounts_AdUnimod
import Definitions.hex_7d.hex_40.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_UnimodGA
import Theorems.hex_c4.hex_ee.Thm_Formalism_IndefR_Eqv_jf_isClosedEmbedding
import Theorems.hex_e6.hex_25.Thm_Formalism_IndefR_Eqv_ga_facts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (fr : UI.Frames D V)
namespace Formalism.IndefR.Eqv
theorem _root_.solution : T2Space (UI.instV fr).Gf ∧ LocallyCompactSpace (UI.instV fr).Gf ∧
    SecondCountableTopology (UI.instV fr).Gf := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ga_facts D V
  have he := jf_isClosedEmbedding fr
  exact ⟨he.isEmbedding.t2Space, he.locallyCompactSpace, he.isInducing.secondCountableTopology⟩
end Formalism.IndefR.Eqv
