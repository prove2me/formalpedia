-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.resI_eq_mk_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:07:31.027239+00:00
-- url     : https://prove2.me/submissions/6729c0c1-f425-4ab9-9f35-1c105bbb951c

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Theorems.hex_d3.hex_1b.Thm_GlobalTheory_GeoActCompare_resI_oToS
import Theorems.hex_7d.hex_3c.Thm_GlobalTheory_GeoActCompare_resI_eq_zero_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GeoActCompare
open NumberField IsDedekindDomain Formalism.L2.DIV
open scoped TensorProduct
variable (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F}
namespace GlobalTheory.GeoActCompare
theorem _root_.solution (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) (s : Formalism.L2.Herm.intAf F E) (a : 𝓞 E) :
    resI F I hI s = Ideal.Quotient.mk I a ↔ s - oToS F E a ∈ idS F I := by
  rw [← resI_eq_zero_iff I hI, map_sub, resI_oToS, sub_eq_zero]
end GlobalTheory.GeoActCompare
