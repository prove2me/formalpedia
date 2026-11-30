-- Prove2me | solution 1 for PositivityTheory.Xgn.A_dotdual_bc.dot_bij
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:24:08.642275+00:00
-- url     : https://prove2.me/submissions/8e9dd75c-8a82-4e0f-b84a-679adbe61a37

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_b2.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_dotdual_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace PositivityTheory.Xgn.A_dotdual_bc
theorem _root_.solution (m : ℕ) : Function.Bijective (dotProductBilin Ω Ω (m := Fin m) (A := Ω)).flip := by
  have h : ⇑(dotProductBilin Ω Ω (m := Fin m) (A := Ω)).flip = ⇑(dotProductEquiv Ω (Fin m)) := by
    funext w
    ext j
    simp [dotProductBilin, dotProductEquiv]
  rw [h]
  exact (dotProductEquiv Ω (Fin m)).bijective
end PositivityTheory.Xgn.A_dotdual_bc
