-- Prove2me | solution 1 for GlobalTheory.HeightCounting.FormsStep.bsupT_fg_span_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:13:02.132569+00:00
-- url     : https://prove2.me/submissions/c7522301-0d87-4f4d-97ca-c1cf65baeb0a

import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_75.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistedLatticeFinitelyGeneratedSpanning
import Theorems.hex_09.hex_11.Thm_GlobalTheory_HeightCounting_FormsStep_bsupT_fg_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep
variable (D : D7) (T : TwR D.LL0 D.nd) (S : RatDat D.ntw)
namespace GlobalTheory.HeightCounting.FormsStep
theorem _root_.solution : ∀ (D : D7) (S : RatDat D.ntw) (In : RatIn D S) (T : TwR D.LL0 D.nd) (i : T.Tw) (j : ℕ) (b : Bool),
    (BsupT D T S i j b).FG ∧
      Submodule.span (FractionRing (T.O i)) (BsupT D T S i j b : Set (FmT D T S i j b)) = ⊤ :=
  fun D S In T i j b => bsupT_fg_span D T S In i j b
end GlobalTheory.HeightCounting.FormsStep
