-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.AltForm.rep_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:35:45.181144+00:00
-- url     : https://prove2.me/submissions/4e267a9e-afa1-4d3f-bb5e-8ecd9b4676a4

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
import Theorems.hex_1c.hex_95.Thm_GlobalTheory_CompanionTheory_AltForm_In_zero
import Theorems.hex_82.hex_c7.Thm_GlobalTheory_CompanionTheory_AltForm_Rep_zero
import Theorems.hex_ba.hex_84.Thm_GlobalTheory_CompanionTheory_AltForm_rep_swap
import Theorems.hex_b2.hex_35.Thm_GlobalTheory_CatH_DSq_sign_swap
import Theorems.hex_f0.hex_44.Thm_GlobalTheory_Cris_Thick_Hom_mem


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
variable {d : ℕ} (E : Frame Φ d)
namespace GlobalTheory.CompanionTheory.AltForm
theorem _root_.solution (hF : IsFil Φ Fil) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) {j q : ℕ}
    {x : Φ.A.obj E.D} (hx : x ∈ (Fil q).S E.D) (π : Equiv.Perm (Fin j)) :
    ∀ (I : Fin j → Fin d) (c : CH.H (gr Fil ((j + q : ℕ) : ℤ)) j),
    Rep (Fil ((j + q : ℕ) : ℤ)) (Fil (((j + q : ℕ) : ℤ) + 1)) (E.form σ I x) c →
    Rep (Fil ((j + q : ℕ) : ℤ)) (Fil (((j + q : ℕ) : ℤ) + 1)) (E.form σ (I ∘ π) x) ((Equiv.Perm.sign π : ℤ) • c) := by
  cases j with
  | zero =>
    obtain rfl : π = 1 := Subsingleton.elim _ _
    intro I c h
    simpa using h
  | succ j =>
    have hπ : π ∈ Submonoid.closure (Set.range fun i : Fin j => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    induction hπ using Submonoid.closure_induction with
    | mem y hy =>
      obtain ⟨k, rfl⟩ := hy
      intro I c h
      have hne : k.castSucc ≠ k.succ := (Fin.castSucc_lt_succ (i := k)).ne
      simp only [Equiv.Perm.sign_swap hne]
      simpa using rep_swap E hF σ hc hx I k h
    | one =>
      intro I c h
      simpa using h
    | mul y z _ _ hy hz =>
      intro I c h
      have := hz _ _ (hy I c h)
      rw [smul_smul] at this
      have e : I ∘ ⇑(y * z) = (I ∘ y) ∘ z := by
        funext i; simp
      rw [e, Equiv.Perm.sign_mul, Units.val_mul, mul_comm]
      exact this
end GlobalTheory.CompanionTheory.AltForm
