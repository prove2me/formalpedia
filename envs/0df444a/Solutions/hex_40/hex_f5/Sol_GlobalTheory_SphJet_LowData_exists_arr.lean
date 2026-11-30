-- Prove2me | solution 1 for GlobalTheory.SphJet.LowData.exists_arr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:48:13.154209+00:00
-- url     : https://prove2.me/submissions/dd1e20ef-94fc-4d8a-85e0-5008a91d3c2a

import Mathlib
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FunJetApply
import Definitions.hex_34.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetRelPermAndCompactVanish
import Definitions.hex_48.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsMultiplicationEquivariantStatement
import Definitions.hex_66.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlWordJetRelationsEqZeroOfNil
import Theorems.hex_67.hex_f5.Thm_GlobalTheory_SphJet_LowData_exists_of_mem
import Theorems.hex_d9.hex_71.Thm_Formalism_REAL_indexArray_ext
import Theorems.hex_f3.hex_4a.Thm_Formalism_REAL_mem_admissibleArrays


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
open GlobalTheory GlobalTheory.SphJet
variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [NormedAddCommGroup W]
  [InnerProductSpace ℂ W] {n : ℕ} {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ V} {Λ : Fin n → ℝ}
  {u : V} {j : W →ₗᵢ[ℂ] V}
namespace GlobalTheory.SphJet
namespace LowData
theorem _root_.solution (hL : LowData ε E Λ u j) {k : ℕ} {F : Arr V n k} (hF : F ∈ arrV0 ε E u k) :
    ∃ G : (Fin k → Fin n × Fin n) → W, arrTo V n k (fun α => j (G α)) = F := by
  have h : ∀ α, ∃ x : W, j x = F α := by
    intro α
    have h1 := (mem_admissibleArrays ε E u F).mp hF α
    apply hL.exists_of_mem
    split_ifs at h1
    · exact h1
    · rw [(Submodule.mem_bot ℂ).mp h1]; exact Submodule.zero_mem _
  choose G hG using h
  exact ⟨G, indexArray_ext fun α => hG α⟩
end LowData
end GlobalTheory.SphJet
