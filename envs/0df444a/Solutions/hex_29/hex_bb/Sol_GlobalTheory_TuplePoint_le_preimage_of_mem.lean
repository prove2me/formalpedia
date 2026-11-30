-- Prove2me | solution 1 for GlobalTheory.TuplePoint.le_preimage_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T13:08:37.551678+00:00
-- url     : https://prove2.me/submissions/7dd3f8bd-f57f-4b7c-b859-41a6a32df134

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
namespace GlobalTheory.TuplePoint
theorem _root_.solution (η : Sp L ⟶ X) [IsDominant η] {W : X.Opens} {x : X} (hx : x ∈ W) :
    ⊤ ≤ η ⁻¹ᵁ W := by
  obtain ⟨q, hq⟩ := η.denseRange.exists_mem_open W.isOpen ⟨x, hx⟩
  intro p _
  obtain rfl : p = q := Subsingleton.elim (α := PrimeSpectrum L) p q
  exact hq
end GlobalTheory.TuplePoint
