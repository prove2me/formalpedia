-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JSW.as_four
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:57:34.095363+00:00
-- url     : https://prove2.me/submissions/2bc06ef5-b289-49c2-9243-ca696aa48f2b

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_8a.hex_2d.Def_Formalism_SharpRestriction_GlobalSchurBounds_LocalCountingBounds
import Definitions.hex_13.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_ZetaZeroFreeRegion
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_5b.hex_8a.Def_Formalism_LocalRingCardinality_DataLevelD
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_48.hex_95.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_GaloisMapComplexConjugation
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_99.hex_61.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_RamDiscr
import Definitions.hex_83.hex_4f.Def_Development_AutomorphicArithmetic_ConductorsKronecker_dataField
import Definitions.hex_d8.hex_ae.Def_Development_AutomorphicArithmetic_ConductorsKronecker_Imports
import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
import Theorems.hex_07.hex_42.Thm_UpperTheory_GL_dataField


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions
open scoped Pointwise
open Formalism.MainNotions.GlobalTheoryTheory.JSW
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes MeasureTheory IsDedekindDomain
open scoped TensorProduct ENNReal
namespace Formalism.MainNotions.GlobalTheoryTheory.JSW
theorem _root_.solution {α β γ δ : Sort*} {A : α → Prop} {B : β → Prop} {C : γ → Prop} {Dd : δ → Prop}
    {Q : α → β → γ → δ → Prop} :
    ((∃ a, A a) ∧ (∃ b, B b) ∧ (∃ c, C c) ∧ (∃ d, Dd d) ∧
        ∀ a b c d, A a → B b → C c → Dd d → Q a b c d) ↔
      AllSome A fun a => AllSome B fun b => AllSome C fun c => AllSome Dd fun d => Q a b c d := by
  unfold AllSome
  constructor
  · rintro ⟨ha, hb, hc, hd, h⟩
    exact ⟨ha, fun a ha' => ⟨hb, fun b hb' => ⟨hc, fun c hc' => ⟨hd, fun d hd' => h a b c d ha' hb' hc' hd'⟩⟩⟩⟩
  · rintro ⟨⟨a, ha⟩, h⟩
    obtain ⟨⟨b, hb⟩, h2⟩ := h a ha
    obtain ⟨⟨c, hc⟩, h3⟩ := h2 b hb
    exact ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, (h3 c hc).1,
      fun a' b' c' d' ha' hb' hc' hd' => (((h a' ha').2 b' hb').2 c' hc').2 d' hd'⟩
end Formalism.MainNotions.GlobalTheoryTheory.JSW
