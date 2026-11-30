-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NilChangeVar.two_mul_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:29:04.574278+00:00
-- url     : https://prove2.me/submissions/0021cffa-7d9e-4fea-ae9c-0b4cc5f20d5c

import Mathlib
import Definitions.hex_0f.hex_5a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_QuotVanish
import Definitions.hex_f5.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqZeroOfCommuteOfSeparable
import Theorems.hex_f8.hex_3b.Thm_GlobalTheory_CompanionTheory_NilChangeVar_eq_zero_of_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4 PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NilChangeVar
variable {n : ℕ}
local notation "cj" => (starRingEnd ℂ)
local notation "Mx" => Matrix (Fin n) (Fin n) ℂ
variable {W₁ W₂ : Submodule ℂ (Fin n → ℂ)}
namespace GlobalTheory.CompanionTheory.NilChangeVar
theorem _root_.solution {A B : Mx} (hA : ∀ y ∈ W₂, A *ᵥ y = 0) (hB : B ∈ nilrad W₁ W₂) : A * B = 0 :=
  eq_zero_of_mulVec fun y => by rw [← Matrix.mulVec_mulVec]; exact hA _ (hB.1 y)
end GlobalTheory.CompanionTheory.NilChangeVar
