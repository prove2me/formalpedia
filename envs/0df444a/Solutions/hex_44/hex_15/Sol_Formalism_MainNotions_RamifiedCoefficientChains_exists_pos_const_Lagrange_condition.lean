-- Prove2me | solution 1 for Formalism.MainNotions.RamifiedCoefficientChains.exists_pos_const_Lagrange_condition
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:12:31.032564+00:00
-- url     : https://prove2.me/submissions/d3565168-964c-4c92-ba40-c59ded7ab177

import Mathlib
import Definitions.hex_1c.hex_49.Def_Formalism_SharpRestriction_LevelLetterCocycles_RamifiedCoefficientChains
import Definitions.hex_b7.hex_62.Def_Formalism_JumpKernelCokernel_LengthTheoremsWithEarlier
import Definitions.hex_d0.hex_a7.Def_Formalism_EisensteinCokernelLengths_FactorialValuationBounds_LagrangeIdealSgProof
import Definitions.hex_49.hex_28.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsPosConstLagrangeCondition
import Theorems.hex_2d.hex_cf.Thm_Formalism_MainNotions_RamifiedCoefficientChains_lagrange_of_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.RamifiedCoefficientChains
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.RamifiedCoefficientChains
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) : adm5 D HW F := by
  intro l _ K s LL h S₁ S₂ sg c hd hc E hE
  have hp : ((D.loc l).PD K).p = l := (D.loc l).PD_p K
  have : Fact ((D.loc l).PD K).p.Prime := ⟨((D.loc l).PD K).hp⟩
  refine lagrange_of_val ((D.loc l).v LL) ((D.loc l).PD K).p Subtype.val_injective
    (by rw [hp]; exact (D.loc l).v_l LL)
    (fun x hx => ⟨⟨x, ((D.loc l).v_O LL x).1 hx⟩, rfl⟩) S₁ S₂ sg c hd hc E hE
end Formalism.MainNotions.RamifiedCoefficientChains
