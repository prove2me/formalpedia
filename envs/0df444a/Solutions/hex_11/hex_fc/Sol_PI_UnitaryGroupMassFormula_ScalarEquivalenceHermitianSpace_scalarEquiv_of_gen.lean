-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace.scalarEquiv_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:31:33.165705+00:00
-- url     : https://prove2.me/submissions/86fb8848-4bbf-40ea-bc8c-64f80a0a1ce2

import Mathlib
import Definitions.hex_d8.hex_29.Def_Formalism_PeriodIntegrals_ScalPairs
import Definitions.hex_e7.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarEquivalenceGenerators_ScalarEquivOfGen
import Theorems.hex_c8.hex_c7.Thm_PI_UnitaryGroupMassFormula_ScalarEquivalenceHermitianSpace_finrank_VS
import Theorems.hex_a9.hex_41.Thm_PI_UnitaryGroupMassFormula_ScalarEquivalenceHermitianSpace_tu_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.ScalPairs
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace
theorem _root_.solution (h : ScalarEquivG) (D : D7) (u u' : D.what₂.Word) : ScalarEquiv D u u' := by
  intro F0 Λ hΛ
  obtain ⟨_, hfix, _⟩ := hΛ
  obtain ⟨hlat, _, hlift, _⟩ := hfix
  have key := h D.host.E (VS D) D.R.rS D.R.k (gS D) (finrank_VS D) Λ hlat
    ((Tu D u : ℕ) : D.host.E) ((Tu D u' : ℕ) : D.host.E) (tu_ne_zero D u) (tu_ne_zero D u')
    (lf D F0) hlift
  refine ⟨fun x => ?_, fun {x y} hxy => ?_, fun {x y z} h1 h2 => ?_⟩
  · exact key.refl ⟨x.1.1, x.1.2.1, x.2⟩
  · exact key.symm (x := ⟨x.1.1, x.1.2.1, x.2⟩) (y := ⟨y.1.1, y.1.2.1, y.2⟩) hxy
  · exact key.trans (x := ⟨x.1.1, x.1.2.1, x.2⟩) (y := ⟨y.1.1, y.1.2.1, y.2⟩)
      (z := ⟨z.1.1, z.1.2.1, z.2⟩) h1 h2
end PI.UnitaryGroupMassFormula.ScalarEquivalenceHermitianSpace
