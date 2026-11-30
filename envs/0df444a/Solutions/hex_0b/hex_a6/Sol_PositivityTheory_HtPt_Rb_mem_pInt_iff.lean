-- Prove2me | solution 1 for PositivityTheory.HtPt.Rb.mem_pInt_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:45:51.162525+00:00
-- url     : https://prove2.me/submissions/16d6b350-50f0-4180-b086-29ae6b2ed608

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]
namespace PositivityTheory.HtPt.Rb
theorem _root_.solution (hinj : Function.Injective (algebraMap R C)) (p : ℕ) (r : R) :
    algebraMap R C r ∈ pInt (C := C) R p ↔ r ∈ Ideal.span {(p : R)} := by
  rw [pInt, Submodule.mem_span_singleton, Ideal.mem_span_singleton']
  refine exists_congr fun a => ?_
  rw [Algebra.smul_def, ← map_natCast (algebraMap R C) p, ← map_mul]
  exact hinj.eq_iff
end PositivityTheory.HtPt.Rb
