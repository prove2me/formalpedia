-- Prove2me | solution 1 for GlobalTheory.LagVac.eq_zero_of_symp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T03:13:25.868542+00:00
-- url     : https://prove2.me/submissions/668d4118-b3d0-4bb8-a13e-edbc914766a7

import Mathlib
import Definitions.hex_b9.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HilbertNinetyQuotientHomEqIff
import Definitions.hex_0d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SchwartzBruhatMatrixTranslationModulationIrreduc
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSchroedingerEigenvectorCompactCocycle
import Definitions.hex_9c.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzBStatement
import Definitions.hex_2e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsVacuumTransverseLagrangianLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
open GlobalTheory GlobalTheory.LagVac
open GlobalTheory.WeilM GlobalTheory.VacLoc
variable {k : Type} [Field k] {κ : Type} [Fintype κ]
theorem solution (D : (κ → k) × (κ → k)) (h : ∀ w : (κ → k) × (κ → k), D.1 ⬝ᵥ w.2 - w.1 ⬝ᵥ D.2 = 0) : D = 0 := by
  classical
  ext i
  · have := h (0, Pi.single i 1)
    simpa [dotProduct_single] using this
  · have := h (Pi.single i 1, 0)
    simpa [single_dotProduct] using this
