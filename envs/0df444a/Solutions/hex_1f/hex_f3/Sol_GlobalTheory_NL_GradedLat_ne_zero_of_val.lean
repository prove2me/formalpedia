-- Prove2me | solution 1 for GlobalTheory.NL.GradedLat.ne_zero_of_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:24:01.977658+00:00
-- url     : https://prove2.me/submissions/6c464f9b-24ec-4289-b188-ab9388788468

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_c0.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_a6.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SingleMemOfSupportSubset
import Definitions.hex_2f.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachExpansionLatticeGradedOfLevelLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.GradedLat
variable {L : Type} [Field L] (v : AddValuation L (WithTop ℚ))
namespace GlobalTheory.NL.GradedLat
theorem _root_.solution {s : ℕ} (hs : 1 ≤ s) {u : L} (hu : v (u - 1) = (s : WithTop ℚ)) : u ≠ 0 := by
  rintro rfl
  rw [zero_sub, v.map_neg, v.map_one] at hu
  have : (0 : ℕ) = s := by exact_mod_cast hu
  omega
end GlobalTheory.NL.GradedLat
