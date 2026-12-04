-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan.out_iota
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:00:56.211762+00:00
-- url     : https://prove2.me/submissions/9faa24d2-0138-49b2-a1ab-c02cac0bbf16

import Definitions.hex_19.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_EigInert
import Definitions.hex_8a.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_InertEigenvalues_HeckeSumP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Eig
open PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
variable {G V : Type} [Group G] [AddCommGroup V] [Module ℂ V]
namespace PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
theorem _root_.solution (J : Subgroup G) (t : G) (r : J ⧸ Dsub J t) :
    ∃ k ∈ J, (iota J t r).out = (r.out : G) * t * k := by
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul J ((r.out : G) * t)
  exact ⟨k, k.2, hk⟩
end PositivityTheory.Rg.BcB.F.Eig.HeckeFixedSubspaceSpan
