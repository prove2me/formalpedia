-- Prove2me | solution 3 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.theta_conditions_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:10:12.617232+00:00
-- url     : https://prove2.me/submissions/6e7a4389-7743-4411-9587-fd40238cce8a

import Mathlib
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_05.hex_c9.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkChi
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_9f.hex_eb.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Classical
theorem solution (D : D7) (T : Tor D) (C : ℝ) (e : FamE D) :
    th22 D T C e ↔ ThetaNormIndependent D T e ∧ ThetaMeanBound D T C e ∧ ThetaNormConjugateIndependent D T e ∧ th22U D T e := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold th22; try unfold ThetaNormIndependent; try unfold ThetaMeanBound; first | tauto | simp_all | grind | aesop)
