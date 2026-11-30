-- Prove2me | solution 1 for PositivityTheory.HtPt.Ri.mem_span_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:44:00.849233+00:00
-- url     : https://prove2.me/submissions/1fe517d1-6898-4990-b06a-db0ac32579c1

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_72.hex_27.Def_ReciprocityTheory_DualLattices_SqIdeal
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_15.hex_d1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiEasy
import Definitions.hex_25.hex_b1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfSurj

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
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C] {v : Valuation C NNReal}
namespace PositivityTheory.HtPt.Ri
theorem _root_.solution (hv : v.Integers R) {r c : R}
    (h : algebraMap R C r ∈ Submodule.span R {algebraMap R C c}) : r ∈ Ideal.span {c} := by
  obtain ⟨s, hs⟩ := Submodule.mem_span_singleton.1 h
  refine Ideal.mem_span_singleton'.2 ⟨s, hv.hom_inj ?_⟩
  rw [map_mul, ← hs, Algebra.smul_def]
end PositivityTheory.HtPt.Ri
