-- Prove2me | solution 1 for GlobalTheory.SepReal.embH_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:22:57.338137+00:00
-- url     : https://prove2.me/submissions/e2d9b1a5-6fa7-48a0-8c12-81e49b59a003

import Mathlib
import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_99.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryStabiliserEmbeddingNormLaws
import Theorems.hex_63.hex_69.Thm_GlobalTheory_SepReal_inv_mul_of_mem
import Theorems.hex_e1.hex_d4.Thm_GlobalTheory_SepReal_embH_mul
import Theorems.hex_65.hex_f1.Thm_GlobalTheory_SepReal_embH_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.SepReal
variable {n : ℕ}
variable (e : Option (Fin n) ≃ Fin (n + 1)) {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool}
namespace GlobalTheory.SepReal
theorem _root_.solution (hh : ∀ h ∈ UJset ε', embH e h ∈ UJset ε) {h : Mat n} (hm : h ∈ UJset ε') : (embH e h)⁻¹ = embH e h⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [← embH_mul, inv_mul_of_mem hm, embH_one]
end GlobalTheory.SepReal
