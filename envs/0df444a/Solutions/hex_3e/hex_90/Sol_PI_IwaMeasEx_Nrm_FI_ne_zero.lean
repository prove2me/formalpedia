-- Prove2me | solution 1 for PI.IwaMeasEx.Nrm.FI_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:58:57.898523+00:00
-- url     : https://prove2.me/submissions/cb700ef5-0b79-47e7-8f16-a9a7066b2836

import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_6a.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_AlgebraMapIntMemIntAd
import Theorems.hex_ab.hex_69.Thm_PI_IwaMeasEx_Nrm_mem_uO

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.Nrm
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open Formalism.MainNotions.S
open Formalism.L2.S.S7.GLOne
variable (I : AutInst)
namespace PI.IwaMeasEx.Nrm
theorem _root_.solution (u : (AEf I)ˣ) : FI I u ≠ 0 := by
  obtain ⟨N, hN, hNm, -⟩ := mem_uO I u
  intro h
  have hm : (N : I.E) ∈ (FI I u : Submodule (𝓞 I.E) I.E) := hNm
  rw [h, FractionalIdeal.coe_zero, Submodule.mem_bot] at hm
  exact (Nat.cast_ne_zero.mpr (by omega) : (N : I.E) ≠ 0) hm
end PI.IwaMeasEx.Nrm
