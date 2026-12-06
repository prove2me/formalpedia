-- Prove2me | solution 1 for GlobalTheory.CompRat.exists_isSplit_period
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:07:08.979155+00:00
-- url     : https://prove2.me/submissions/d9b98e1d-122d-4d70-a96c-2473444db8e6

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_be.hex_22.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfDefiniteStatement
import Definitions.hex_c1.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianLatticeSignatureSplitOfIndefiniteStatement
import Definitions.hex_d7.hex_61.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSplitPureTypePeriodOfSignatureSplitStatement
import Definitions.hex_67.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsSplitPeriod
import Theorems.hex_11.hex_04.Thm_GlobalTheory_T_exists_splitPureTypePeriod_of_signatureSplit
import Theorems.hex_4f.hex_e2.Thm_GlobalTheory_T_hermitianLatticeSignatureSplit_of_definite
import Theorems.hex_e1.hex_1c.Thm_GlobalTheory_T_hermitianLatticeSignatureSplit_of_indefinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PureType GlobalTheory.CompRat
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CompRat
namespace GlobalTheory.CompRat
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (σ : KA l →+* ℂ) (g : ℕ) (ty : Fin g → (E →+* ℂ)) (F : FamilyUnif Xo σ ty), 1 ≤ D.p + D.q → σ (baseKA l).ρ = H.rt0 → IsTypeFn H D.p D.q ty → l.A = 1 → (D.p = 0 ∨ D.q = 0 ∨ (3 ≤ D.p + D.q ∧ (∃ D₁ : Datum H, D₁.p = 1 ∧ D₁.q = 0))) → ∀ i, ∃ (P : (F.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (F.Di i) ty P), IsSplit hP := by
  intro E _ _ _ H D l Xo σ g ty F _ _ hty _ hc i
  have hp : (F.Di i).p = D.p := (F.sig i).1
  have hq : (F.Di i).q = D.q := (F.sig i).2
  refine GlobalTheory.T.exists_splitPureTypePeriod_of_signatureSplit E H (F.Di i) g ty (by rw [hp, hq]; exact hty) ?_
  by_cases h0 : D.p = 0 ∨ D.q = 0
  · exact GlobalTheory.T.hermitianLatticeSignatureSplit_of_definite E H (F.Di i) (by rw [hp, hq]; exact h0)
  · have h1 : D.p ≠ 0 := fun h => h0 (Or.inl h)
    have h2 : D.q ≠ 0 := fun h => h0 (Or.inr h)
    rcases hc with h | h | ⟨h3, h4⟩
    · exact absurd h h1
    · exact absurd h h2
    · exact GlobalTheory.T.hermitianLatticeSignatureSplit_of_indefinite E H (F.Di i) h4 (by omega) (by omega) (by omega)
end GlobalTheory.CompRat
