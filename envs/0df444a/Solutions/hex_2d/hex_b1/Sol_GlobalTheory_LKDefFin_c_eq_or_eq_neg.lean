-- Prove2me | solution 1 for GlobalTheory.LKDefFin.c_eq_or_eq_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T22:00:00.904817+00:00
-- url     : https://prove2.me/submissions/968d3919-2c9d-46bd-9aa3-6742b3cddf74

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_d8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkolemNoetherConjugacy
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Definitions.hex_4d.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePairRelated
import Definitions.hex_4f.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicConjugateOfTrivialisation
import Definitions.hex_e0.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNumberFieldInvolutionSimilitudeCentralizerStatement
import Definitions.hex_0b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefinitePairsRatioLocallyRationalTimesNormStatement
import Definitions.hex_00.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDefinitePairClassesFixedMinpolyDegreeOne
import Theorems.hex_9d.hex_72.Thm_GlobalTheory_LKDefFin_norm_sim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKDefFin
open GlobalTheory.LKDef GlobalTheory.LKMid.PairConj
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
namespace GlobalTheory.LKDefFin
theorem _root_.solution (P P' : DPair G) (hγ : P'.γ = P.γ) : P'.c = P.c ∨ P'.c = -P.c := by
  have h1 := norm_sim P
  have h2 := norm_sim P'
  rw [hγ, h1] at h2
  have hN : Module.finrank ℚ G.C ≠ 0 := Module.finrank_pos.ne'
  rcases (pow_eq_pow_iff_of_ne_zero hN).1 h2.symm with h | ⟨h, _⟩
  · exact Or.inl (Units.ext h)
  · exact Or.inr (Units.ext (by rw [h, Units.val_neg]))
end GlobalTheory.LKDefFin
