-- Prove2me | Definitions.hex_8e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCf
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousCf
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T15:16:29.503351+00:00
-- url     : https://prove2.me/theorems/8e1aff11-fc25-5c7f-bef9-9aae52da06a2
-- title:
--   Continuous Cf
-- statement:
--   Definitions and structural lemmas for Continuous Cf, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ContinuousCf.lean

import Mathlib
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsOrthonormalBasis
import Theorems.hex_7f.hex_48.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_rec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.LowTypeDetermined GlobalTheory.TypeSum
open scoped InnerProductSpace Topology
noncomputable section
namespace GlobalTheory.TypeSumCtrl
def allWords {α : Type} {k : ℕ} (E : Fin k → α) (m : ℕ) : List (List α) :=
  Nat.rec [[]] (fun _ T => [] :: T.flatMap fun l => (List.ofFn E).map fun X => X :: l) m
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {ε : Fin n → Bool} {σ : Mx n → (H →L[ℂ] H)} {k : ℕ}
def cf (E : Fin k → Mx n) (X : Mx n) : ℝ := ∑ i, |((X * (E i)ᴴ).trace).re|
end GlobalTheory.TypeSumCtrl
end


