-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.Rep.eq_zero_of_cob
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T17:45:17.527919+00:00
-- url     : https://prove2.me/submissions/ae0072be-9d64-4794-a75b-cbde4b44c6f2

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_81.hex_87.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_unique
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_d8.hex_22.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_of_cob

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
namespace Rep
theorem _root_.solution {m n : ℕ} {z : Co Φ.A n} {c : CH.H (gr Fil (m : ℤ)) n} (h : Rep (Fil m) (Fil ((m : ℤ) + 1)) z c)
    (hc : Cob Fil m n z) : c = 0 :=
  Rep.unique h (Rep.of_cob (Rep.zero _ _ n) (by simpa using hc))
end Rep
end GlobalTheory.CompanionTheory.AltForm
