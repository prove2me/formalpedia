-- Prove2me | solution 3 for Formalism.MainNotions.LiftingTheory.mem_gradedIdeal_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:01:00.563941+00:00
-- url     : https://prove2.me/submissions/64da5f64-967b-486a-acb7-289a1a282844

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open PowerSeries
variable {O : Type} [CommRing O]
theorem solution (ϖ : O) (k : ℕ) (f : PowerSeries O) :
    f ∈ gradedIdeal ϖ k ↔ ∀ j, coeff j f ∈ Ideal.span {ϖ} ^ (k - j) := by
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold gradedIdeal; try unfold coeff; try unfold Ideal.span; first | tauto | simp_all | grind | aesop)
