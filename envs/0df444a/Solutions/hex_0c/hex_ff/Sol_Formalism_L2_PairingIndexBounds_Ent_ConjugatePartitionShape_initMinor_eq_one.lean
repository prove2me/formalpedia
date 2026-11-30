-- Prove2me | solution 1 for Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape.initMinor_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:38:37.19761+00:00
-- url     : https://prove2.me/submissions/849621ae-328c-4d9a-bc86-38beb3d491e4

import Definitions.hex_26.hex_74.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_CoefProd
import Mathlib
import Definitions.hex_79.hex_4d.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_ShapeEvenHolds
import Theorems.hex_c9.hex_9f.Thm_Formalism_L2_PairingIndexBounds_Ent_ConjugatePartitionShape_initMinor_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS
open Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape
namespace Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape
theorem _root_.solution (B : Type) [CommRing B] {r n s : ℕ} (J : Fin s → Fin r) (hs : s ≤ n) (h0 : s = 0) :
    initMinor B (n := n) J hs = 1 := by
  subst h0
  exact initMinor_zero B J hs
end Formalism.L2.PairingIndexBounds.Ent.ConjugatePartitionShape
