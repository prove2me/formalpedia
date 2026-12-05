-- Prove2me | solution 1 for Formalism.L2.KerInert.FrLocB.homL_le_intS
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:37:40.470473+00:00
-- url     : https://prove2.me/submissions/1c766c30-54af-4c79-b9d2-7f05d4cf267e

import Definitions.hex_4c.hex_e7.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsFrONB
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_8b.hex_a2.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PSelfDual
import Definitions.hex_a8.hex_cd.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FrLocB
import Theorems.hex_91.hex_f4.Thm_Formalism_L2_KerInert_FrLocB_isInt_one
import Theorems.hex_e6.hex_e3.Thm_Formalism_L2_KerInert_FrLocB_mem_stdL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.FrLocB
open NumberField
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
variable {D : D7}
theorem solution (N N' : ℕ) : homL D (Formalism.MainNotions.StandardLatticesGL3.stdL D N) (Formalism.MainNotions.StandardLatticesGL3.stdL D N') ≤ intS (D := D) N N' := by
  unfold homL
  refine Submodule.span_le.mpr fun A hA => ?_
  show ∀ a c, IsInt (D := D) (A a c)
  intro a c
  have h1 : (Pi.single c (1 : D.host.E) : Fin N → D.host.E) ∈ Formalism.MainNotions.StandardLatticesGL3.stdL D N := by
    rw [mem_stdL]
    intro i
    by_cases h : i = c
    · subst h
      rw [Pi.single_eq_same]
      exact isInt_one
    · rw [Pi.single_eq_of_ne h]
      exact Submodule.zero_mem _
  have h2 := (mem_stdL _).mp (hA _ h1) a
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
