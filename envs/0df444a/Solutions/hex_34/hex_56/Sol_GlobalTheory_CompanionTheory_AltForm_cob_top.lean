-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.cob_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:44:14.474168+00:00
-- url     : https://prove2.me/submissions/7250e1b4-0ca9-46d1-a040-d44d8888079d

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_e6.hex_74.Thm_GlobalTheory_CompanionTheory_AltForm_cp_neg_right
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_CompanionTheory_AltForm_cp_zero_left
import Theorems.hex_76.hex_6c.Thm_GlobalTheory_CompanionTheory_AltForm_dd_cp
import Theorems.hex_08.hex_aa.Thm_P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0
import Theorems.hex_af.hex_3b.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_of_dd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
namespace GlobalTheory.CompanionTheory.AltForm
theorem _root_.solution (hF : IsFil Φ Fil) {j : ℕ} {u : Co Φ.A j} (hu : In (Fil (j : ℤ)) u) (hdu : dd j u = 0)
    {p : Co Φ.A 1} (hp : In (Fil ((2 : ℕ) : ℤ)) p) {S : Co Φ.A 2} (hS : dd 1 p = -S) (h : j + 2 = j + 1 + 1) :
    Cob Fil (j + 2) (j + 1 + 1) (cp h u S) := by
  have e : cp h u S = (-((-1 : ℤ) ^ j)) • dd (j + 1) (cp rfl u p) := by
    rw [dd_cp, hdu, cp_zero_left, zero_add, hS, cp_neg_right, smul_smul, neg_mul, ← mul_pow]
    simp
  rw [e]
  exact Cob.of_dd _ (In.mulc' hF rfl hu hp rfl)
end GlobalTheory.CompanionTheory.AltForm
