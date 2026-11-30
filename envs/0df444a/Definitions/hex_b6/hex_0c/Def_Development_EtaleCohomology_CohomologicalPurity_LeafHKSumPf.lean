-- Prove2me | Definitions.hex_b6.hex_0c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHKSumPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafHKSumPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:37:45.442617+00:00
-- url     : https://prove2.me/theorems/b60c8245-cd15-55ff-a3c0-6e929d2289b6
-- title:
--   Leaf HKSum Pf
-- statement:
--   Definitions and structural lemmas for Leaf HKSum Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafHKSumPf.lean

import Definitions.hex_1e.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSumPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
variable {R : Type} [CommRing R] {A : Type} {K : A → Cx R} {c : Cofan K}
instance hasColShv : HasColimitsOfShape (Discrete A) (Shv R) := by
  have : IsGrothendieckAbelian.{1} (Shv R) := inferInstance
  have : HasColimitsOfSize.{1, 1} (Shv R) := IsGrothendieckAbelian.hasColimits (Shv R)
  have : HasColimitsOfSize.{0, 0} (Shv R) := hasColimitsOfSizeShrink.{0, 0, 1, 1} _
  infer_instance
def hcp (hc : IsColimit c) (p : ℤ) : IsColimit ((HomologicalComplex.eval (Shv R) (ComplexShape.up ℤ) p).mapCocone c) :=
  haveI : PreservesColimitsOfShape (Discrete A) (HomologicalComplex.eval (Shv R) (ComplexShape.up ℤ) p) := inferInstance
  isColimitOfPreserves _ hc
variable {L : Cx R} {n : ℤ}
def glue (hc : IsColimit c) (y : ∀ a, Cochain (K a) L n) : Cochain c.pt L n :=
  Cochain.mk fun p q hpq => (hcp hc p).desc
    ⟨L.X q, Discrete.natTrans fun j => (y j.as).v p q hpq⟩
end LateralTheory.CohomologicalPurity.TubeCut.SumCut.HKSumPf
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut
open HKSumPf
end LateralTheory.CohomologicalPurity.TubeCut.SumCut


