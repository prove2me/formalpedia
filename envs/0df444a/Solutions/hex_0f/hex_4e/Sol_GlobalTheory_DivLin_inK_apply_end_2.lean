-- Prove2me | solution 2 for GlobalTheory.DivLin.inK_apply_end
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:35:18.579528+00:00
-- url     : https://prove2.me/submissions/25883449-c2d3-4dae-b67a-b31e46831410

import Mathlib
import Definitions.hex_f2.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ConjugateOrderData
import Definitions.hex_9b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledRestrictionEndomorphisms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct GlobalTheory.CMVal GlobalTheory.IndefiniteRowSideFullHecke.DifferentConductorValuations
open Classical
open GlobalTheory GlobalTheory.DivLin
variable {O : Type} [CommRing O] [IsDomain O] {K : Type} [Field K] [Algebra O K] [IsFractionRing O K]
  {H : Type} [AddCommGroup H] [Module O H]
theorem solution (f : Module.End O H) (h : H) : inK K H (f h) = f.baseChange K (inK K H h) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
