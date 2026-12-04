-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.tm_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T17:08:34.261812+00:00
-- url     : https://prove2.me/submissions/f2f4b458-a9a0-4dce-8f4b-04660d383368

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_a9.hex_d0.Thm_GlobalTheory_CompanionTheory_CupAssocC_term_term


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
theorem _root_.solution {p m n : ℕ} (s : ComposableArrows C n) (f : Co Φ.A p) (g : Fin (m + 1) → Fin (n + 1)) (hg : Monotone g)
    (g' : Fin (p + 1) → Fin (m + 1)) (hg' : Monotone g') :
    (Φ.A.map (s.map (homOfLE (Fin.le_last (g (Fin.last m)))))).hom (tm (hg.functor ⋙ s) f g' hg') =
      tm s f (g ∘ g') (hg.comp hg') :=
  GlobalTheory.CompanionTheory.CupAssocC.term_term (CH.modF Φ.A) s f g hg g' hg'
end GlobalTheory.CompanionTheory.AltForm
