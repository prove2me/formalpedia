-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolySes.ses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:35:21.71351+00:00
-- url     : https://prove2.me/submissions/2d7d1327-1c5c-44e8-8bb8-ae84661a44dd

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_6d.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMap
import Theorems.hex_58.hex_0e.Thm_GlobalTheory_CompanionTheory_PolySes_dX_eq
import Theorems.hex_15.hex_d6.Thm_GlobalTheory_CompanionTheory_PolySes_sqMap_j_inj
import Theorems.hex_42.hex_53.Thm_GlobalTheory_CompanionTheory_PolySes_dX_surj
import Theorems.hex_ec.hex_ef.Thm_GlobalTheory_CompanionTheory_PolySes_dX_exact
import Theorems.hex_b9.hex_a3.Thm_GlobalTheory_CompanionTheory_PolySes_dX_nat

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
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolySes
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C}
namespace GlobalTheory.CompanionTheory.PolySes
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {Φ : PDF R C} (Q : Poly Φ) {d : ℕ} (E : Frame Φ (d + 1))
    (a b : ℤ → IdF Φ.A) (r : ℤ), (∀ r' T, (b r').S T ≤ (a r').S T) → Q.Crit a r → Q.Crit a (r - 1) → Q.Crit b r → Q.Crit b (r - 1) →
    ∃ β : Cut.P0 Q ⋙ Cut.U E ⋙ sq (a r) (b r) ⟶ Cut.P0 Q ⋙ Cut.U E ⋙ sq (a (r - 1)) (b (r - 1)),
      (∀ X, Function.Injective ((Functor.whiskerRight (Cut.jNat (E := E) Q) (sq (a r) (b r))).app X).hom) ∧
      (∀ X, Function.Exact ((Functor.whiskerRight (Cut.jNat (E := E) Q) (sq (a r) (b r))).app X).hom (β.app X).hom) ∧
      (∀ X, Function.Surjective (β.app X).hom) ∧
      ∀ (X : Pt E) (c c' : ℕ →₀ Φ.A.obj X.T) (z : sqM (a r) (b r) (Q.P X.T)) (z' : sqM (a (r - 1)) (b (r - 1)) (Q.P X.T)),
        (∀ k, c' k = c (k + 1)) →
        z.1 = Ideal.Quotient.mk _ (c.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) →
        z'.1 = Ideal.Quotient.mk _ (c'.sum fun k y => (Φ.A.map (Q.j X.T)).hom y * Φ.dp k (Q.X X.T)) →
        (β.app X).hom z = z' := by
  intro R _ C _ Φ Q d E a b r hle h₁ h₂ h₃ h₄
  refine ⟨{ app := fun X => ModuleCat.ofHom (dX Q h₁ h₂ h₃ h₄ X.T)
            naturality := fun X Y φ => ?_ }, fun X => ?_, fun X => ?_, fun X => ?_, ?_⟩
  · ext z
    exact dX_nat Q h₁ h₂ h₃ h₄ φ z
  · exact sqMap_j_inj Q h₃ _ X.T
  · exact dX_exact Q h₁ h₂ h₃ h₄ X.T
  · exact dX_surj Q h₁ h₂ h₃ h₄ X.T
  · intro X c c' z z' hk hz hz'
    have e : sh c = c' := Finsupp.ext fun k => (hk k).symm
    exact dX_eq Q h₁ h₂ h₃ h₄ z z' c hz (by rw [e]; exact hz')
end GlobalTheory.CompanionTheory.PolySes
