-- Prove2me | solution 1 for GlobalTheory.DeRham.IsPolForm.pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T01:01:27.262131+00:00
-- url     : https://prove2.me/submissions/e8b0f7a4-b04b-4117-b5e6-2e639f54703c

import Mathlib
import Definitions.hex_3b.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CrystallineConnectionFormCoboundaryZero
import Definitions.hex_bb.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomLieEquivScalarTmul
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_1e.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsKSValueOneOfRetraction
import Theorems.hex_37.hex_88.Thm_GlobalTheory_DeRham_isChern_pull
import Theorems.hex_39.hex_92.Thm_GlobalTheory_DeRham_wedgeForm_apply
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_CatCoh_CoefMap_pullCohomologyTwo_cup
import Theorems.hex_46.hex_f2.Thm_GlobalTheory_Cris_IsMor_pullCohomologyTwo_cup
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding epsScale
open ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.GrpTangent GlobalTheory.CatCoh GlobalTheory.Cris
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
variable {R R' R'' : Type} [CommRing R] [CommRing R'] [CommRing R''] {I : Ideal R} {I' : Ideal R'}
  {I'' : Ideal R''} {S S' S'' : Scheme.{0}}
variable (κ : DividedPowers I) (t : S ⟶ Sp R) (A : Over S) [GrpObj A]
variable {κ t A}
namespace GlobalTheory.DeRham
namespace IsPolForm
theorem _root_.solution {L : LB A.left} {ψ : LinearMap.BilinForm R (Crys κ t A)}
    (h : IsPolForm κ t A L ψ) {κ' : DividedPowers I'} {t' : S' ⟶ Sp R'} {A' : Over S'} [GrpObj A']
    {σ : R →+* R'} {b : S' ⟶ S} {φ : A'.left ⟶ A.left} (m : GrpMor κ t A κ' t' A' σ b φ) :
    ∃ ψ', IsPolForm κ' t' A' (L.pull φ) ψ' ∧
      ∀ x x' y y', m.Corr x x' → m.Corr y y' → ψ' x' y' = σ (ψ x y) := by
  obtain ⟨n, a, b, hL, rfl⟩ := h
  refine ⟨wedgeForm κ' t' A' (fun k ↦ m.pull (a k)) (fun k ↦ m.pull (b k)), ?_, ?_⟩
  · unfold IsPolForm
    refine ⟨n, fun k ↦ m.pull (a k), fun k ↦ m.pull (b k), ?_, rfl⟩
    have hc := isChern_pull m.isMor hL
    simp only [map_sum, IsMor.pullCohomologyTwo_cup] at hc
    exact hc
  · intro x x' y y' hx hy
    rw [wedgeForm_apply, wedgeForm_apply, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hx (a k), hy (b k), hx (b k), hy (a k), map_sub, map_mul, map_mul]
end IsPolForm
end GlobalTheory.DeRham
