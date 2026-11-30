-- Prove2me | solution 1 for GlobalTheory.TuplePoint.le_point_preimage_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:51:14.345599+00:00
-- url     : https://prove2.me/submissions/f64dc885-cb2b-4363-9b2d-6c7c80db882f

import Mathlib
import Definitions.hex_14.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsClosedImmersionIffPullRatio
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_e4.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_AwayLiftCompFromZeroRingHom
import Definitions.hex_2b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ValRPullbackTwistingSheafTransition
import Theorems.hex_bc.hex_ec.Thm_GlobalTheory_TuplePoint_point_str
import Theorems.hex_57.hex_15.Thm_GlobalTheory_ProjPoint_ofHom_preimage_basicOpen
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply


attribute [reassoc] GlobalTheory.TuplePoint.point_str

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
variable {r M : ℕ}
variable {t : Fin (r + 1) → L} {ht : t ≠ 0}
namespace GlobalTheory.TuplePoint
theorem _root_.solution (i : Fin (r + 1)) :
    ⊤ ≤ point o t ht ⁻¹ᵁ chart o r i ↔ t i ≠ 0 := by
  rw [point, ProjPoint.ofHom_preimage_basicOpen _ _ _ Nat.one_pos (X_mem o r i)]
  show (⊤ : Opens (PrimeSpectrum L)) ≤ PrimeSpectrum.basicOpen ((aeval t).toRingHom (X i)) ↔ _
  constructor
  · intro hle h0
    have hm := hle (show (default : PrimeSpectrum L) ∈ (⊤ : Opens (PrimeSpectrum L)) from trivial)
    rw [PrimeSpectrum.mem_basicOpen] at hm
    apply hm
    simp [h0]
  · intro h1 p _
    rw [PrimeSpectrum.mem_basicOpen, Ideal.eq_bot_of_prime p.asIdeal]
    simpa using h1
end GlobalTheory.TuplePoint
