-- Prove2me | Definitions.hex_ad.hex_51.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliWordProductDecayBoundUniform
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliWordProductDecayBoundUniform
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T17:52:18.587236+00:00
-- url     : https://prove2.me/theorems/ad519da2-bb76-5ece-8234-d987606e6d70
-- title:
--   Capelli Word Product Decay Bound Uniform
-- statement:
--   Definitions and structural lemmas for Capelli Word Product Decay Bound Uniform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/CapelliWordProductDecayBoundUniform.lean

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
namespace GlobalTheory.CapelliFoldBound
open Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.JCx2
variable {k r : ℕ} (Wp Wq : Type) [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
def UnifOp (o : ℕ) (Θ : (Mat k r → (Wq →L[ℂ] Wp)) → Mat k r → (Wq →L[ℂ] Wp)) : Prop :=
  (∀ F, CkOn (⊤ : ℕ∞) (GV k r) F → CkOn (⊤ : ℕ∞) (GV k r) (Θ F)) ∧
  ∃ K : ℝ, 0 ≤ K ∧ ∀ (A : ℝ) (m : ℕ) (F : Mat k r → (Wq →L[ℂ] Wp)) (b : ℝ), CkOn (⊤ : ℕ∞) (GV k r) F →
    CCle A (m + o) F b → CCle A m (Θ F) (K * b)
variable {Wp Wq}
end GlobalTheory.CapelliFoldBound
namespace GlobalTheory
end GlobalTheory


