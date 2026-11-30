-- Prove2me | solution 1 for GlobalTheory.SmGL.IrrRep.nonempty_equiv_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:49:25.187881+00:00
-- url     : https://prove2.me/submissions/b762e330-4097-4377-aec4-2e20c23a29f5

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL
variable (G : Type) [Group G] [TopologicalSpace G]
attribute [instance] IrrRep.acg IrrRep.mod
variable {G} {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.SmGL
namespace IrrRep
theorem _root_.solution (σ : IrrRep G) : Nonempty (σ.cl.rep.ρ.Equiv σ.ρ) :=
  IrrRep.cl_eq_iff.1 (IrrCl.cl_rep _)
end IrrRep
end GlobalTheory.SmGL
