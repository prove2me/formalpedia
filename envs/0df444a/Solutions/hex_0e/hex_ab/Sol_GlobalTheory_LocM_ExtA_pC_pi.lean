-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.pC_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:10:33.986152+00:00
-- url     : https://prove2.me/submissions/7b481e7b-ba84-4d45-8cb2-c4e4ebda3dcb

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi
import Theorems.hex_1f.hex_e9.Thm_GlobalTheory_LocM_ExtA_zz_of_pi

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
theorem _root_.solution (H : ∀ v, (G v).pC) : (ExtA.pi G).pC := by
  rintro ⟨v, y⟩ hy N
  obtain ⟨⟨e, h₁⟩, h₂⟩ := H v y hy N
  refine ⟨⟨e, fun Z hZ => h₁ (Z v) (ExtA.zz_of_pi G hZ v)⟩, fun b hb => ?_⟩
  cases b with
  | none => exact fun e χ hχ d => h₂ none hb e χ hχ (d v)
  | some n => exact fun e χ hχ d => h₂ (some n) hb e χ hχ (d v)
end ExtA
end GlobalTheory.LocM
