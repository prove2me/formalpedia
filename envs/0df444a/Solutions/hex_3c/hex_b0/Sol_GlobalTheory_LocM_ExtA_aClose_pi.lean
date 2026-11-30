-- Prove2me | solution 1 for GlobalTheory.LocM.ExtA.aClose_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:09:32.880126+00:00
-- url     : https://prove2.me/submissions/af24af59-9cfc-44f2-92e6-6aa3c14677ce

import Mathlib
import Definitions.hex_f4.hex_94.Def_Formalism_SharpRestriction_Divisibility_ModuliIntegralCharts
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_1c.hex_35.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtensionPropertyPi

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
theorem _root_.solution (H : ∀ v, (G v).aClose) : (ExtA.pi G).aClose := by
  rintro n Z' hn hZ ⟨v, CQ⟩
  obtain ⟨c, s, m, hc, h⟩ := H v n (Z' v) hn (hZ v) CQ
  have hi : Function.Injective (Sigma.mk (β := fun w => (G w).CrvS (Z' w)) v) := sigma_mk_injective
  refine ⟨c, s.map ⟨_, hi⟩, Function.extend (Sigma.mk v) m 0, hc, fun τ i h₁ h₂ => ?_⟩
  refine (h τ i h₁ h₂).trans (Eq.trans ?_ (Finset.sum_map s ⟨_, hi⟩ _).symm)
  refine Finset.sum_congr rfl fun C _ => ?_
  exact congrArg (fun k : ℕ => (k : ℤ) * (G v).degGr C τ i) (hi.extend_apply m 0 C).symm
end ExtA
end GlobalTheory.LocM
