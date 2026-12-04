-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_AltForm_In_mulc__ae8fb6f8f2a0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T17:37:28.829273+00:00
-- url     : https://prove2.me/submissions/7b0f25ab-90bd-475d-bd65-a07cbe8fd006

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_88.hex_84.Thm_GlobalTheory_CompanionTheory_AltForm_In_lvl
import Theorems.hex_91.hex_c1.Thm_GlobalTheory_CompanionTheory_AltForm_In_mulc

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
namespace In
theorem _root_.solution (hF : IsFil Φ Fil) {p q n a b c : ℕ} (h : p + q = n) {f : Co Φ.A p} {g : Co Φ.A q}
    (hf : In (Fil a) f) (hg : In (Fil b) g) (hc : a + b = c) : In (Fil c) (cp h f g) :=
  In.lvl hc (hf.mulc hF h hg)
end In
end GlobalTheory.CompanionTheory.AltForm
