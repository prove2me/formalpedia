-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.dd_gm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:37:28.75857+00:00
-- url     : https://prove2.me/submissions/be3d1f04-a593-4750-bf60-b3373f4f249a

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_5b.hex_33.Thm_GlobalTheory_CompanionTheory_AltForm_dd_one_apply
import Theorems.hex_0c.hex_2f.Thm_GlobalTheory_CompanionTheory_AltForm_cp_one_one_apply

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
theorem _root_.solution {a : Co Φ.A 1} (hJ : In Φ.J a) (ha : dd 1 a = 0) (h : 1 + 1 = 2) :
    dd 1 (gm a) = -cp h a a := by
  funext s
  have ea := congrFun ha s
  rw [dd_one_apply, Pi.zero_apply] at ea
  have key : ∀ (g : Fin 2 → Fin 3) (hg : Monotone g), tm s (gm a) g hg = Φ.dp 2 (tm s a g hg) := fun g hg =>
    Φ.dp_map _ 2 (hJ (hg.functor ⋙ s))
  rw [dd_one_apply, key, key, key, Pi.neg_apply, cp_one_one_apply]
  have h0 := hJ.tm s (Fin.succAbove 0) (Fin.strictMono_succAbove 0).monotone
  have h2 := hJ.tm s (Fin.succAbove 2) (Fin.strictMono_succAbove 2).monotone
  have e1 : tm s a (Fin.succAbove 1) (Fin.strictMono_succAbove 1).monotone =
      tm s a (Fin.succAbove 2) (Fin.strictMono_succAbove 2).monotone +
      tm s a (Fin.succAbove 0) (Fin.strictMono_succAbove 0).monotone := by linear_combination -ea
  rw [e1, Φ.dp_add 2 h2 h0]
  have e2 : Finset.HasAntidiagonal.antidiagonal 2 = {((0 : ℕ), (2 : ℕ)), (1, 1), (2, 0)} := by decide
  rw [e2, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only []
  rw [Φ.dp_zero h2, Φ.dp_zero h0, Φ.dp_one h2, Φ.dp_one h0]
  ring
end GlobalTheory.CompanionTheory.AltForm
