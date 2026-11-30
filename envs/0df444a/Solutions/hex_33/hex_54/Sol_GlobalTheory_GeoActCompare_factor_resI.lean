-- Prove2me | solution 1 for GlobalTheory.GeoActCompare.factor_resI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:29:01.599661+00:00
-- url     : https://prove2.me/submissions/e9c321d3-a044-410a-b1f4-f3d1d0789f63

import Mathlib
import Definitions.hex_56.hex_81.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TameInvariantLevelAction
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Theorems.hex_4f.hex_a0.Thm_GlobalTheory_GeoActCompare_exists_sub_mem
import Theorems.hex_09.hex_df.Thm_GlobalTheory_GeoActCompare_resI_eq_mk_iff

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
theorem _root_.solution {I J : Ideal (𝓞 E)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥) (h : I ≤ J) (s : Formalism.L2.Herm.intAf F E) :
    Ideal.Quotient.factor h (resI F I hI s) = resI F J hJ s := by
  obtain ⟨a, ha⟩ := exists_sub_mem I hI s
  rw [(resI_eq_mk_iff I hI s a).2 ha, (resI_eq_mk_iff J hJ s a).2 (Ideal.map_mono h ha)]
  rfl
end GlobalTheory.GeoActCompare
