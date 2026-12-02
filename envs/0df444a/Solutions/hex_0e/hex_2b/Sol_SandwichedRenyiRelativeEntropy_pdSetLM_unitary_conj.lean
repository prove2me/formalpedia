-- Prove2me | solution 1 for SandwichedRenyiRelativeEntropy.pdSetLM_unitary_conj
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T02:31:04.480826+00:00
-- url     : https://prove2.me/submissions/2f250451-164b-4a9f-a90d-da88d09d9e58

import Definitions.hex_97.hex_13.Def_Quantum_QuantumEntropy_Common_PositiveDefiniteTensor
import Definitions.hex_a6.hex_5f.Def_Quantum_QuantumEntropy_Common_TracePositiveDefinite
import Definitions.hex_e7.hex_c3.Def_Quantum_QuantumEntropy_SandwichedRenyi_JointConvexityLinear
import Definitions.hex_7e.hex_7a.Def_Quantum_QuantumEntropy_SandwichedRenyi_PositiveDefiniteLinear
import Theorems.hex_83.hex_c6.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_star_conjugate


set_option autoImplicit true
open QuantumState
open scoped ComplexOrder NNReal Topology
open SandwichedRenyiRelativeEntropy
open MeasureTheory QuantumChannel TensorProduct GeneralizedPerspectiveFunction
universe u₅
variable {ℋ : Type u₅} [Qudit ℋ] [Nontrivial ℋ]
omit [Nontrivial ℋ]
namespace SandwichedRenyiRelativeEntropy
theorem _root_.solution {A : L ℋ} (hA : A ∈ pdSetLM (ℋ := ℋ))
    (V : unitary (L ℋ)) :
    (V : L ℋ) * A * star (V : L ℋ) ∈ pdSetLM (ℋ := ℋ) := by
  -- Conjugation preserves `pdSetLM` when `B` is a unit; apply with `B = star V`.
  have hV_unit : IsUnit (star (V : L ℋ)) := by
    refine ⟨⟨star (V : L ℋ), (V : L ℋ), ?_, ?_⟩, rfl⟩
    · exact (Unitary.mem_iff.mp V.property).1
    · exact (Unitary.mem_iff.mp V.property).2
  have h := pdSetLM_star_conjugate hA hV_unit
  rwa [star_star] at h
end SandwichedRenyiRelativeEntropy
