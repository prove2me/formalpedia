-- Prove2me | solution 1 for GlobalTheory.GlEmbed.cT_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:01:09.779754+00:00
-- url     : https://prove2.me/submissions/0ee31469-d99b-48f4-b0da-a3693a9b81a8

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_66.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGLEmbeddingUnitaryAdelicSplitPlaceBasis

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl ValuativeRel NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GlEmbed
variable {A k : Type} [CommRing A] [Field k] {m : Type} [Fintype m] [DecidableEq m]
variable (c : A →+* A) (e : A) (pr : A →+* k) (sec : k →+ A) (J Ji : Matrix m m A)
namespace GlobalTheory.GlEmbed
theorem _root_.solution (hh : Formalism.UG.cT c J = J) (P Q : Matrix m m A) :
    Formalism.UG.cT c P * J * Formalism.UG.cT c Q = Formalism.UG.cT c (Q * J * P) := by
  rw [Formalism.UG.cT_mul, Formalism.UG.cT_mul, hh, Matrix.mul_assoc]
end GlobalTheory.GlEmbed
