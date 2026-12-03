-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__g_split_of_inj_e63ceb92cb31
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:31:39.702519+00:00
-- url     : https://prove2.me/submissions/fa600ce7-a55e-4608-b177-73453129abed

import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_01.hex_75.Def_Formalism_GaloisCohomology_GaloisCohomologyProofs_LdataNonempty
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_cc.hex_f7.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlacesOverNcardOfSplitInj
import Theorems.hex_3a.hex_51.Thm_P2M_Formalism_BasicNotions_Examples__placesOver_ncard_of_split_inj_178e4da66502

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal
variable {R : Ranks} (H : Host R)
namespace Formalism.BasicNotions.Examples₂
theorem _root_.solution (hinj : Function.Injective R.h)
    (hg : ∀ k, ¬ H.g k ∣ H.condN ∧ jacobiSym (-(H.q : ℤ)) (H.g k) = 1 ∧
      jacobiSym (-(H.d : ℤ)) (H.g k) = 1 ∧
      ((H.g k : ZMod (2 ^ (R.e + 2))) = 1 ∨ (H.g k : ZMod (2 ^ (R.e + 2))) = -1)) :
    ∀ k, (placesOver H.E (H.g k)).ncard = Module.finrank ℚ H.E := by
  intro k
  have : Fact (H.g k).Prime := ⟨H.g_prime k⟩
  obtain ⟨h1, h2, h3, h4⟩ := hg k
  exact placesOver_ncard_of_split_inj H hinj (H.g k) h1 h2 h3 h4
end Formalism.BasicNotions.Examples₂
