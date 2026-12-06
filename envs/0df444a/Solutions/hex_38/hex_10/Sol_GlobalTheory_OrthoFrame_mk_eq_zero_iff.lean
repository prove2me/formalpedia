-- Prove2me | solution 1 for GlobalTheory.OrthoFrame.mk_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T02:11:01.759229+00:00
-- url     : https://prove2.me/submissions/8dbf77a1-1298-4a89-95ca-19088be1d25f

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
import Definitions.hex_bd.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepresentModRingOfIntegers
import Definitions.hex_7c.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftBasisModN
import Definitions.hex_c8.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOrthonormalOfFinite
import Definitions.hex_47.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBasisModN
import Theorems.hex_c4.hex_e9.Thm_Reformulated_AutPerF_Bst_mk_eq_zero_iff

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

theorem solution (N : ℕ) (x : 𝓞 E) :
    Ideal.Quotient.mk (idealN E N) x = 0 ↔ ∃ b : 𝓞 E, x = N • b := by
  rw [Ideal.Quotient.eq_zero_iff_mem, idealN, Ideal.mem_span_singleton, dvd_iff_exists_eq_mul_right]
  simp [nsmul_eq_mul]
