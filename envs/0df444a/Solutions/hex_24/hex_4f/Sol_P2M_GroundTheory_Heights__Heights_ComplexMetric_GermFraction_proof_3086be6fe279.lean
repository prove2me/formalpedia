-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ComplexMetric_GermFraction_proof_3086be6fe279
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:31:30.043158+00:00
-- url     : https://prove2.me/submissions/2b582fc9-499b-48e6-893d-37049e63f4fb

import Mathlib
import Definitions.hex_98.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_Statements
import Definitions.hex_68.hex_87.Def_GroundTheory_HeightsAndTheta_Heights_ComplexMetrics_PGermFraction

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace GroundTheory.Arith.SchemeCoh
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GroundTheory.Heights₂.Heights
namespace ComplexMetric.GermFraction
theorem _root_.solution : ComplexMetric.GermFraction.Statement.{u} := by
  intro A _ N V g q hq
  obtain ⟨W, hqW, i, d, r, s, hs, hw⟩ := g.2 ⟨q, hq⟩
  refine ⟨W, hqW, i.le, d, r.1, s.1, r.2, s.2, fun y hy => hs ⟨y, hy⟩, ?_⟩
  intro ρ w y hy h
  have e1 : (Proj.stalkIso (ProjSpace.grading A N) y).hom.hom
      ((projectiveSpace A N).presheaf.germ V y (i.le hy) g) = g.1 ⟨y, i.le hy⟩ :=
    Proj.stalkIso'_germ _ V y (i.le hy) g
  rw [evalStalkProj, RingHom.comp_apply, e1]
  have e2 : g.1 ⟨y, i.le hy⟩ = _ := hw ⟨y, hy⟩
  rw [e2, evalAtPrime_mk]
end ComplexMetric.GermFraction
end GroundTheory.Heights₂.Heights
