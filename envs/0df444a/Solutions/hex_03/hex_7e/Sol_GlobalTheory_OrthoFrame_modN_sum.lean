-- Prove2me | solution 1 for GlobalTheory.OrthoFrame.modN_sum
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:47:45.912069+00:00
-- url     : https://prove2.me/submissions/721307b9-60f7-4262-9ddb-25c9ae1982dc

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
import Definitions.hex_bd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentModRingOfIntegers
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftBasisModN
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.OrthoFrame
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {H : Host E} {D : Datum H} {N : ℕ}
theorem solution {ι : Type} (s : Finset ι) (f : ι → D.La) (h : ∀ i ∈ s, D.ModN N (f i)) :
    D.ModN N (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    rcases h a (Finset.mem_insert_self a s) with ⟨b, hb⟩
    rcases ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) with ⟨c, hc⟩
    exact ⟨b + c, by rw [hb, hc, smul_add]⟩
