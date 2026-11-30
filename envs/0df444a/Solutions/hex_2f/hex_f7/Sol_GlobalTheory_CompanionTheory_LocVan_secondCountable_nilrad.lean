-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocVan.secondCountable_nilrad
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T08:20:06.71362+00:00
-- url     : https://prove2.me/submissions/f0bf31d7-f8f8-4fcb-a708-af7635e2cd00

import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_a2.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableNilrad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocVan
variable {n : ℕ}

theorem solution (W₁ W₂ : Submodule ℂ (Fin n → ℂ)) :
    SecondCountableTopology (nilrad W₁ W₂) := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  exact TopologicalSpace.Subtype.secondCountableTopology _

