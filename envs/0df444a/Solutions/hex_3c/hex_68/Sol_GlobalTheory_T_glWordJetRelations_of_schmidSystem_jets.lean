-- Prove2me | solution 1 for GlobalTheory.T.glWordJetRelations_of_schmidSystem_jets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T06:05:40.165565+00:00
-- url     : https://prove2.me/submissions/8fbefd37-77ff-40b2-a6b8-34fe411a217d

import Mathlib
import Definitions.hex_e1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsOfSchmidSystemJets
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_11.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsOfSchmidSystemJetsStatement
import Theorems.hex_08.hex_64.Thm_GlobalTheory_SphJet_FunRel_jetRel_funJet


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
theorem _root_.solution : ∀ (V W : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W] [InnerProductSpace ℂ W] (n : ℕ) (ε : Fin n → Bool) (E : Fin n → Fin n → Module.End ℂ V) [CompleteSpace W] (Λ : Fin n → ℝ) (u : V) (j : W →ₗᵢ[ℂ] V) (f : Matrix (Fin n) (Fin n) ℂ → (W →L[ℂ] W)), AnalyticAt ℂ f 1 → FunEquiv ε E j f → FunSchmid ε E Λ u j f → JetRel ε E Λ u j (funJet ε f) := by
  first | exact @GlobalTheory.SphJet.FunRel.jetRel_funJet | exact GlobalTheory.SphJet.FunRel.jetRel_funJet | (intros; apply GlobalTheory.SphJet.FunRel.jetRel_funJet <;> assumption)
end _root_.GlobalTheory.T
