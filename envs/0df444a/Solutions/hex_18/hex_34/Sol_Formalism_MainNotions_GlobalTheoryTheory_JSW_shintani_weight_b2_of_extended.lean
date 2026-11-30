-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JSW.shintani_weight_b2_of_extended
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:16:14.61128+00:00
-- url     : https://prove2.me/submissions/a56cae3d-fdae-4b87-9e80-f96a5416aa0c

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
import Theorems.hex_fd.hex_3a.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_as_congr
import Theorems.hex_bc.hex_e9.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_as_two
import Theorems.hex_0d.hex_89.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_onH_congr
import Theorems.hex_02.hex_3d.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_onH_swap
import Theorems.hex_51.hex_4f.Thm_Formalism_MainNotions_GlobalTheoryTheory_JSW_onSD_iff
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
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) (M : ℕ) (J : Matrix (Fin M) (Fin M) E)
namespace Formalism.MainNotions.GlobalTheoryTheory.JSW
theorem _root_.solution (h : StandardLattice.SW1b2 F E σ M J) : UnusedSlot34.SWb2 F E σ M J := by
  intro hM β hβ d b Φ Φinf Φf Φv hmeas hpos hpure hposv hprod
  have h1 := h hM β hβ d b (fun X => ENNReal.ofReal (Φ X).re) (fun X => ENNReal.ofReal (Φinf X).re)
    Φf Φv (Complex.measurable_re.comp hmeas).ennreal_ofReal hpure hposv (fun X => by
      rw [hprod X, Complex.mul_re, (hpos _).2, zero_mul, sub_zero, ENNReal.ofReal_mul (hpos _).1])
  exact ((as_congr fun ψ _ => onH_congr F E σ M J fun μ 𝓕 =>
    (onSD_iff F E σ M J ψ 1 _ _ _ _ _).trans (as_congr fun _ _ => as_congr fun _ _ =>
      as_congr fun _ _ => as_congr fun _ _ => as_two)).trans (onH_swap F E σ M J)).mp h1
end Formalism.MainNotions.GlobalTheoryTheory.JSW
