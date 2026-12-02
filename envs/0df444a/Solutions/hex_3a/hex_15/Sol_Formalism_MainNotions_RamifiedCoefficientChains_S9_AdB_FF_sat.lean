-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB.FF_sat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T13:50:10.475437+00:00
-- url     : https://prove2.me/submissions/27230b28-6e97-4162-9646-60a812d89571

import Definitions.hex_77.hex_09.Def_Formalism_SharpRestriction_LevelLetterCocycles_UniversalGeneralOfRestriction
import Definitions.hex_66.hex_4c.Def_Formalism_SharpRestriction_LevelLetterCocycles_EvaluationAtUniformizerPower
import Definitions.hex_cd.hex_fe.Def_Formalism_SharpRestriction_LevelLetterCocycles_DualLemmaOfDeterminant
import Definitions.hex_65.hex_b2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvOZeroHigh
import Definitions.hex_4c.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_RkMultVNonneg
import Definitions.hex_de.hex_6d.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientImageDivisibility_FilDimOf
import Definitions.hex_7a.hex_aa.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingClausesAtUniformizer
import Theorems.hex_84.hex_0f.Thm_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_mem_FF
import Theorems.hex_ef.hex_a3.Thm_P2M_Formalism_MainNotions_RamifiedCoefficientChains_S9_AdB_mem_of_smul__95b04d98500e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical Module Submodule
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains Formalism.MainNotions.RamifiedCoefficientChains.S9 Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
variable {O LL : Type*} [CommRing O] [IsDomain O] [Field LL] [Algebra O LL] [IsFractionRing O LL]
variable {ι : Type*} [Fintype ι]
namespace Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
theorem _root_.solution (G : Submodule LL (ι → LL)) : Formalism.MainNotions.UnusedSlot80.UnivF.Sat (FF (O := O) G) := by
  intro a z ha hz
  rw [mem_FF, map_smul] at hz
  exact mem_of_smulι G ha hz
end Formalism.MainNotions.RamifiedCoefficientChains.S9.AdB
