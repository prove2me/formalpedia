-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Sa2Prod.mul_det_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:57:48.984638+00:00
-- url     : https://prove2.me/submissions/34736d8b-2398-4ccc-a436-8bec1f43cf15

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2c.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PlaneStrongApproxProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 Filter
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Sa2Prod
open Matrix Formalism.UG
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CompanionTheory.Sa2Prod
theorem _root_.solution (d : R) {A B : Matrix n n R} (h : ∀ i j, d * A i j = d * B i j) :
    d * A.det = d * B.det := by
  let I : Ideal R := LinearMap.ker (LinearMap.mulLeft R d)
  have hI : ∀ x y : R, d * x = d * y → Ideal.Quotient.mk I x = Ideal.Quotient.mk I y := by
    intro x y hxy
    refine Ideal.Quotient.eq.2 ?_
    change d * (x - y) = 0
    rw [mul_sub, hxy, sub_self]
  have hmap : (Ideal.Quotient.mk I).mapMatrix A = (Ideal.Quotient.mk I).mapMatrix B := by
    ext i j
    exact hI _ _ (h i j)
  have h2 : Ideal.Quotient.mk I A.det = Ideal.Quotient.mk I B.det := by
    rw [RingHom.map_det, RingHom.map_det, hmap]
  have h3 : A.det - B.det ∈ I := Ideal.Quotient.eq.1 h2
  have h4 : d * (A.det - B.det) = 0 := h3
  rw [mul_sub] at h4
  exact sub_eq_zero.1 h4
end GlobalTheory.CompanionTheory.Sa2Prod
