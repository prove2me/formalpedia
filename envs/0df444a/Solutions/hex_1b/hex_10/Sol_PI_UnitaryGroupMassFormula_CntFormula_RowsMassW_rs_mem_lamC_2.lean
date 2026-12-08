-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.rs_mem_lamC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T08:42:18.669105+00:00
-- url     : https://prove2.me/submissions/93ec99c0-c6ab-47d8-97d7-066b8358f907

import Mathlib
import Definitions.hex_c9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RsMemPerpIff
import Definitions.hex_76.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LatticeFlagExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} {F0 : FlagG (VS D) D.R.rS T} {f : Fin D.R.rS → (VS D).V}
  {M : Submodule (𝓞 D.host.E) (WbQ D F0)}
theorem solution {v : (VS D).V} : v ∈ lamC D F0 f M ↔
    (∀ a, star ((VS D).hT (F0.e a) v) ∈ (aaI D a)⁻¹) ∧
    (∃ w : perpS (VS D) F0.X, (w : (VS D).V) = vPr D F0 f v ∧ (Submodule.Quotient.mk w : WbQ D F0) ∈ M) ∧
    ∀ a, (VS D).hT (f a) (vPr D F0 f v) ∈ aaI D a := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
