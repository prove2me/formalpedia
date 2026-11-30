-- Prove2me | solution 1 for GlobalTheory.TuplePoint.valMap_baseRingHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T11:18:56.312942+00:00
-- url     : https://prove2.me/submissions/fb1b403e-658e-4e2e-ad13-de599a85e7c9

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG valR lbPow LBIso)
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open GlobalTheory.QCoh.Qcqs GlobalTheory.ProjSpace GlobalTheory.Points
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.TuplePoint
variable {L : Type} [Field L] {X Y : Scheme.{0}}
variable {o : Type} [CommRing o] [Algebra o L]
namespace GlobalTheory.TuplePoint
theorem _root_.solution {η : Sp L ⟶ X} {f : X ⟶ Sp o} (hf : η ≫ f = spMap (algebraMap o L))
    {W : X.Opens} (h : ⊤ ≤ η ⁻¹ᵁ W) (a : o) :
    (valMap η W h).hom ((baseRingHom f W).hom a) = algebraMap o L a := by
  rw [← valR_eq η W h]
  exact valR_constFn_of_over f (algebraMap o L) η hf W h a
end GlobalTheory.TuplePoint
