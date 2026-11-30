-- Prove2me | solution 1 for GlobalTheory.PicDiv.LinSys.isCoprime_of_not_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:26:25.596589+00:00
-- url     : https://prove2.me/submissions/b734faaf-6886-409b-9cd1-614c0dad5dec

import Mathlib
import Definitions.hex_47.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormDegreeBoundPolynomialCombination
import Definitions.hex_61.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapNormMemSpan
import Definitions.hex_44.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLowDegreeCoordsModMul
import Definitions.hex_1e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDegLtTwoCorrectionSimple
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDimensionalBoundedIn

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.PicDiv GlobalTheory.PicDiv.LinSys
namespace GlobalTheory.PicDiv.LinSys
theorem _root_.solution {A : Type} [CommRing A] {M D : Ideal A} (hM : M.IsMaximal)
    (h : ¬ D ≤ M) : IsCoprime M D := by
  rw [Ideal.isCoprime_iff_sup_eq]
  by_contra h'
  exact h (le_sup_right.trans (hM.eq_of_le h' le_sup_left).ge)
end GlobalTheory.PicDiv.LinSys
