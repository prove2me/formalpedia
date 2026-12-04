-- Prove2me | solution 2 for GlobalTheory.PMon.Twist.scalGL_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:41:30.124991+00:00
-- url     : https://prove2.me/submissions/f8bd7b6a-d18f-47ce-9855-d92c3b1631a1

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_d5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScalGLCommute

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Twist
namespace GlobalTheory.PMon.Twist
theorem _root_.solution (n : Type) [Fintype n] [DecidableEq n] {R : Type} [CommRing R] (u : Rˣ) :
    ((scalGL n u : GL n R) : Matrix n n R) = Matrix.scalar n (u : R) := rfl
end GlobalTheory.PMon.Twist
