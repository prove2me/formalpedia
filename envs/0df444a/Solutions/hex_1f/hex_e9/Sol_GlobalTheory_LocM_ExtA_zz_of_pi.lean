-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.zz_of_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:42:01.673296+00:00
-- url     : https://prove2.me/submissions/c6a3a90e-31d3-4a77-9366-1c4b2c4a313c

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_a5.hex_06.Thm_GlobalTheory_LocM_Loc_bs_pi
import Theorems.hex_85.hex_52.Thm_GlobalTheory_LocM_ExtA_pi_blowUp_jIdl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
open Formalism.BasicNotions Formalism.MainNotions NumberField
variable {D : D7} {r j p : ℕ} {ι : Type}
variable [Finite ι] [Nonempty ι] {L : ι → ModuliIntegralCharts.Loc D r j p} (G : ∀ v, ModuliIntegralCharts.ExtA D (L v))
namespace GlobalTheory.LocM
namespace ExtA
theorem _root_.solution {N : ℕ} {Z : (Loc.pi L).Mdl} (h : (ExtA.pi G).ZZ N Z) (v : ι) : (G v).ZZ N (Z v) := by
  induction h with
  | base b hb => rw [Loc.bs_pi]; exact .base b hb
  | flag s _ ih => exact .flag (s v) ih
  | blow I _ hp hc ih => exact .blow (I v) ih (hp v) fun y e χ => hc ⟨v, y⟩ e χ
  | diag c _ _ ih₁ ih₂ => exact .diag (c v) ih₁ ih₂
  | jblow b d hb => rw [ExtA.pi_blowUp_jIdl]; exact .jblow b (d v) hb
end ExtA
end GlobalTheory.LocM
