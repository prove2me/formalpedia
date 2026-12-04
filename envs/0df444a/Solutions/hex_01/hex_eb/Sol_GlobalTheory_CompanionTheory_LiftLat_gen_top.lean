-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LiftLat.gen_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T18:33:44.009151+00:00
-- url     : https://prove2.me/submissions/3a06fe7a-b386-432b-9817-196673e765d7

import Mathlib
import Definitions.hex_37.hex_7c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BasisB
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_7b.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlmostFiniteModuleBoundedTorsionStatement
import Definitions.hex_25.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InverseLimitCohomologyComparisonStatement
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_9d.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftPOfBounds
import Theorems.hex_bf.hex_30.Thm_GlobalTheory_CompanionTheory_LiftLat_gen
import Theorems.hex_d5.hex_60.Thm_GlobalTheory_CompanionTheory_LiftLat_sqMk_eq_zero
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LiftLat
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
namespace GlobalTheory.CompanionTheory.LiftLat
theorem _root_.solution (c : R) (b : ℕ → IdF A) (hb : ∀ n T, (b (n + 1)).S T ≤ (b n).S T)
    (hmem : ∀ n T (x : A.obj T), x ∈ (b n).S T ↔ ∃ y : A.obj T, x = c ^ n • y)
    (htors : ∀ T (x : A.obj T), c • x = 0 → x = 0) (j k : ℕ)
    (h1 : ∀ (x : CH.H (CH.modF A) (j + 1)) (n : ℕ), c ^ n • x = 0 → c ^ k • x = 0)
    (h2 : ∀ x : CH.H (CH.modF A) j, (∀ n : ℕ, ∃ y, x = c ^ n • y) → c ^ k • x = 0)
    (h3 : ∀ x : ℕ → CH.H (CH.modF A) j, (∀ n, ∃ y, x (n + 1) - x n = c ^ n • y) →
      ∃ z : CH.H (CH.modF A) j, ∀ n, ∃ y, z - c ^ k • x n = c ^ n • y) :
    (∀ x : ∀ n, CH.H (sq (IdF.top A) (b n)) j,
      (∀ n, (sqLe (fun _ => le_rfl) (hb n)).pull j (x (n + 1)) = x n) →
      ∃ z : CH.H (CH.modF A) j, ∀ n, (toSq (IdF.top A) (b n) fun _ => rfl).pull j z = c ^ (2 * k) • x n) ∧
    ∀ z : CH.H (CH.modF A) j, (∀ n, (toSq (IdF.top A) (b n) fun _ => rfl).pull j z = 0) → c ^ k • z = 0 := by
  refine gen (G := fun n => sq (IdF.top A) (b n)) c (fun n => toSq (IdF.top A) (b n) fun _ => rfl)
    (fun n => sqLe (fun _ => le_rfl) (hb n)) (fun n T => (toSq (IdF.top A) (b n) fun _ => rfl).τ T)
    (fun n T => (sqLe (fun _ => le_rfl) (hb n)).τ T) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) ?_ ?_ ?_ htors j k h1 h2 h3
  · intro n T x
    rfl
  · intro n T y
    obtain ⟨y, hy⟩ := y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, rfl⟩
  · intro n T x
    exact (sqMk_eq_zero (IdF.top A) (b n) (show A.obj T from x) trivial).trans (hmem n T x)
end GlobalTheory.CompanionTheory.LiftLat
