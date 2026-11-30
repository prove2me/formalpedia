-- Prove2me | Definitions.hex_b5.hex_2c.Def_Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf
-- name    : Development_EtaleCohomology_CohomologicalPurity_LeafChainsSumPf
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T19:37:19.945443+00:00
-- url     : https://prove2.me/theorems/b52c4691-a105-59c6-9c5f-eb2a64c57d3e
-- title:
--   Leaf Chains Sum Pf
-- statement:
--   Definitions and structural lemmas for Leaf Chains Sum Pf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafChainsSumPf.lean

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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
def zeroColim {D : Type*} [Category* D] {J : Type*} [Category* J] (G : D ⥤ C) (hG : ∀ X, IsZero (G.obj X))
    {K : J ⥤ D} (s : Cocone K) : IsColimit (G.mapCocone s) where
  desc _ := 0
  fac _ _ := (hG _).eq_of_src _ _
  uniq _ _ _ := (hG _).eq_of_src _ _
variable (R : Type) [CommRing R]
instance hasCoprodShv (A : Type) : HasColimitsOfShape (Discrete A) (Shv R) := by
  have : HasColimitsOfSize.{1, 1} (Shv R) := IsGrothendieckAbelian.hasColimits (Shv R)
  have : HasColimitsOfSize.{0, 0} (Shv R) := hasColimitsOfSizeShrink.{0, 0, 1, 1} _
  infer_instance
end LateralTheory.CohomologicalPurity.TubeCut.SumCut.ChainsSumPf
namespace LateralTheory.CohomologicalPurity.TubeCut.SumCut
end LateralTheory.CohomologicalPurity.TubeCut.SumCut


