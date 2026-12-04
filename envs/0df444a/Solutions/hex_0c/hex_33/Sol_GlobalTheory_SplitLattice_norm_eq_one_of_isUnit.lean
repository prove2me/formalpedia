-- Prove2me | solution 1 for GlobalTheory.SplitLattice.norm_eq_one_of_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:04:55.521784+00:00
-- url     : https://prove2.me/submissions/71d7f213-e22f-44ee-b98d-143790308295

import Mathlib
import Definitions.hex_92.hex_46.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwConj
import Definitions.hex_72.hex_38.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FourierMatch
import Definitions.hex_05.hex_94.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorOfSeparableCharpolyField
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CyclicVectorSemilocalOfCyclicVectorField
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_3a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormEqOneOfIsUnit
import Theorems.hex_9c.hex_7f.Thm_GlobalTheory_SplitLattice_norm_le_one
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Tw Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitLattice
variable {E : Type} [NormedField E] [IsUltrametricDist E]
namespace GlobalTheory.SplitLattice
theorem _root_.solution {x : (ball : ValuationSubring E)} (hx : IsUnit x) : ‖(x : E)‖ = 1 := by
  obtain ⟨u, rfl⟩ := hx
  have h0 : ((u : (ball : ValuationSubring E)) : E) * ((u⁻¹ : (ball : ValuationSubring E)ˣ) : E) = 1 :=
    congrArg Subtype.val u.mul_inv
  have h := congrArg norm h0
  rw [norm_mul, norm_one] at h
  have h1 := norm_le_one (u : (ball : ValuationSubring E))
  have h2 := norm_le_one ((u⁻¹ : (ball : ValuationSubring E)ˣ) : (ball : ValuationSubring E))
  nlinarith [norm_nonneg ((u : (ball : ValuationSubring E)) : E),
    norm_nonneg (((u⁻¹ : (ball : ValuationSubring E)ˣ) : (ball : ValuationSubring E)) : E)]
end GlobalTheory.SplitLattice
