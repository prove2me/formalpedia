-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.SX.kappa_commute_lowering_gamma
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T06:56:31.180555+00:00
-- url     : https://prove2.me/submissions/63f6114b-9501-481e-88eb-bf3067c625f8

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4 Formalism.FourierDecayAlt.P.NFx4.SX
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.NF Formalism.REAL Formalism.QuantumDeterminants
noncomputable section
variable {P : M.Par} {A : Type} [Ring A] [StarRing A] [Algebra ℂ A]
variable {d : Q.NFData P A} (hd : Hyp d)
include hd
theorem _root_.solution (f : M.Ty P → ℂ) (u v : ℂ) : Commute (d.κ f) (d.L.GG * d.L.m0 u * d.L.GG * d.L.l0 v)  := by
  have cg : ∀ f, Commute (d.κ f) d.L.GG := fun f => (hd.kc f).2.2.2.2.1
  have cm : ∀ (f : M.Ty P → ℂ) (w : ℂ), Commute (d.κ f) (d.L.m0 w) := by
    intro f w
    unfold Formalism.FourierDecayAlt.R.LevelData.m0
    exact (hd.kc f).2.1.neg_right.sub_right ((Algebra.commute_algebraMap_right _ _).mul_right
      ((hd.kc f).2.2.1.mul_right (hd.kc f).2.2.2.2.2))
  have cl : ∀ (f : M.Ty P → ℂ) (w : ℂ), Commute (d.κ f) (d.L.l0 w) := by
    intro f w
    unfold Formalism.FourierDecayAlt.R.LevelData.l0
    exact (hd.kc f).1.neg_right.sub_right ((Algebra.commute_algebraMap_right _ _).mul_right
      ((hd.kc f).2.2.2.1.mul_right (hd.kc f).2.2.2.2.2))
  exact (((cg f).mul_right (cm f u)).mul_right (cg f)).mul_right (cl f v)

