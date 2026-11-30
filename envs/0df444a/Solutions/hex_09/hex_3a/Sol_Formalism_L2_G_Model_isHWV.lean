-- Prove2me | solution 1 for Formalism.L2.G.Model.isHWV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:27:41.719213+00:00
-- url     : https://prove2.me/submissions/8ac859e4-6c7e-41a1-b62b-f7ebc4817b21

import Definitions.hex_ed.hex_02.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SwRowGenMonomial
import Definitions.hex_e4.hex_c8.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_ElementaryDivisorBasis
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Theorems.hex_da.hex_37.Thm_Formalism_L2_G_Model_wt_mem
import Theorems.hex_78.hex_17.Thm_Formalism_L2_G_Model_rowNu_self
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_0c.hex_55.Thm_Formalism_GradedWeylDivisibility_hwRaise
import Theorems.hex_3b.hex_1b.Thm_Formalism_GradedWeylDivisibility_hwRowWeight
import Theorems.hex_41.hex_66.Thm_Formalism_L2_G_Model_sw_Dop_rowDiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility
variable (K : Type) [Field K] (k : ℕ) (ν : Fin k → ℕ)
variable {K k ν}
variable (K k ν)
variable {K k ν}
namespace Formalism.L2.G.Model
theorem _root_.solution (hν : Antitone ν) : IsHWV (EV K k ν) (fun a => (ν a : ℤ)) (hwV K k ν hν) := by
  refine ⟨fun h => hwNe K k k le_rfl ν (congrArg Subtype.val h), ?_, fun a b hab => ?_⟩
  · have := wt_mem (hwV K k ν hν) (rowNu (r := k) ν) (hwRowWeight K k k le_rfl ν hν)
    rwa [rowNu_self] at this
  · apply Subtype.ext
    show Dop K a b (hw K le_rfl ν) = 0
    rw [sw_Dop_rowDiv]
    exact hwRaise K k k le_rfl ν a b 1 hab le_rfl
end Formalism.L2.G.Model
