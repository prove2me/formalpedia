-- Prove2me | solution 1 for Formalism.MainNotions.StandardLattice.baseChange_preserves_unitary_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:13:26.909614+00:00
-- url     : https://prove2.me/submissions/a4e8de89-6968-4b5f-bd04-4da6749b56cb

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
import Theorems.hex_6c.hex_71.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_sw1a1_iff_swa1
import Theorems.hex_a2.hex_7a.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_sw1a2_iff_swa2
import Theorems.hex_73.hex_69.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_sw1b1_iff_swb1
import Theorems.hex_f1.hex_19.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_shintani_weight_c1_iff
import Theorems.hex_8e.hex_c8.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_shintani_weight_c2_iff
import Theorems.hex_65.hex_23.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_shintani_weight_c3_iff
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
namespace _root_.Formalism.MainNotions.StandardLattice
theorem _root_.solution (D : D7) (h : UnusedSlot34.Conclusion₂)
    (hb2 : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
      (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
        StandardLattice.SW1b2 F E σ M J) : StandardLattice.Conclusion1 D := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := h
  intro F E _ _ _ _ _ σ hσ M J hJ
  exact ⟨(sw1a1_iff_swa1 F E σ M J).mpr (h1 F E σ hσ M J hJ), (sw1a2_iff_swa2 F E σ M J).mpr (h2 F E σ hσ M J hJ),
    (sw1b1_iff_swb1 F E σ M J).mpr (h3 F E σ hσ M J hJ), hb2 F E σ hσ M J hJ,
    (shintani_weight_c1_iff F E σ M J).mpr (h5 F E σ hσ M J hJ), (shintani_weight_c2_iff F E σ M J).mpr (h6 F E σ hσ M J hJ),
    (shintani_weight_c3_iff F E σ M J).mpr (h7 F E σ hσ M J hJ)⟩
end _root_.Formalism.MainNotions.StandardLattice
end Formalism.MainNotions.GlobalTheoryTheory.JSW
