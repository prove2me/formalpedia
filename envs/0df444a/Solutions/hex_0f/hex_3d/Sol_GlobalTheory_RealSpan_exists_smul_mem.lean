-- Prove2me | solution 1 for GlobalTheory.RealSpan.exists_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T03:39:20.958515+00:00
-- url     : https://prove2.me/submissions/c2c885fc-88b0-4fc1-8c96-1881b22e57e4

import Mathlib
import Definitions.hex_c1.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LayerProd
import Definitions.hex_aa.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_CenteredPerpendicularSets
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_e3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpSetBaseChange
import Definitions.hex_60.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutPointLatticeIntersectionSelfDualProperties
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoveringRadiiIff
import Definitions.hex_93.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImportsMore
import Definitions.hex_cb.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ComplexSpanAtRealPlaceAutPointLatticeProperties
import Theorems.hex_ec.hex_ef.Thm_GlobalTheory_IntegralBoundFlagMeasures_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Count GlobalTheory.IndefiniteRowSideFullHecke.CenteredPerpendicularSets Formalism.MainNotions.S Formalism.HN Formalism.REAL Matrix NumberField Finset
noncomputable section
open GlobalTheory GlobalTheory.RealSpan
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.RealSpan
theorem _root_.solution (Λ : Submodule (𝓞 E) (Fin n → E)) (y : Fin n → E)
    (hy : y ∈ Submodule.span E (Λ : Set (Fin n → E))) :
    ∃ c : 𝓞 E, c ≠ 0 ∧ c • y ∈ Λ := by
  first
  | exact @_root_.GlobalTheory.IntegralBoundFlagMeasures.main
  | exact _root_.GlobalTheory.IntegralBoundFlagMeasures.main
  | (apply _root_.GlobalTheory.IntegralBoundFlagMeasures.main <;> assumption)
  | (intros; apply _root_.GlobalTheory.IntegralBoundFlagMeasures.main <;> assumption)
  | (intros; apply @_root_.GlobalTheory.IntegralBoundFlagMeasures.main <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.IntegralBoundFlagMeasures.main ..)
end GlobalTheory.RealSpan
