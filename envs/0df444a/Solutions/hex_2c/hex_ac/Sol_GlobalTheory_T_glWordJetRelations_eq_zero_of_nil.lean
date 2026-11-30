-- Prove2me | solution 1 for GlobalTheory.T.glWordJetRelations_eq_zero_of_nil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:24.454294+00:00
-- url     : https://prove2.me/submissions/57e77edf-0175-4886-96a3-d94d1eb93eb6

import Mathlib
import Definitions.hex_66.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsEqZeroOfNil
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsEqZeroOfNilStatement
import Theorems.hex_8f.hex_db.Thm_GlobalTheory_SphJet_jetRel_eq_zero_of_nil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.SphJet
open scoped InnerProductSpace ComplexOrder Matrix.Norms.L2Operator
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) (lam : Fin n → ℝ) (u : V) (j : W →ₗᵢ[ℂ] V) (B : List (Fin n × Fin n) → W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ), LowData ε E (LamOf ε lam) u j → (∀ a b : Fin n, a < b → ε a ≠ ε b → 2 * (n : ℝ) + 1 ≤ lam a - lam b) → JetRel ε E (LamOf ε lam) u j B → B [] = 0 → ∀ l, B l = 0 := by
  first | exact @GlobalTheory.SphJet.jetRel_eq_zero_of_nil | exact GlobalTheory.SphJet.jetRel_eq_zero_of_nil | (intros; apply GlobalTheory.SphJet.jetRel_eq_zero_of_nil <;> assumption)
end _root_.GlobalTheory.T
