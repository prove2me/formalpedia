-- Prove2me | solution 1 for GlobalTheory.PointInterp.exists_symmetric_interpolating
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:18:35.506218+00:00
-- url     : https://prove2.me/submissions/4e75dcfa-3f5d-438b-be88-b5ee241125cd

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_d8.hex_de.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemNonzeroLocusIffMemBasicOpenChart
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusProdSec
import Definitions.hex_5d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsSymmetricInterpolating
import Theorems.hex_29.hex_39.Thm_GlobalTheory_PointInterp_top_le_iff
import Theorems.hex_35.hex_eb.Thm_GlobalTheory_PointInterp_exists_separating
import Theorems.hex_5e.hex_ef.Thm_GlobalTheory_PointInterp_mem_nonzeroLocus_of_prodSec
import Theorems.hex_c2.hex_9b.Thm_GlobalTheory_BoxSection_mem_nonzeroLocus_prodSec
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_39.hex_76.Thm_GlobalTheory_PrimNorm_hasGen_nested
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_49.hex_eb.Thm_GlobalTheory_exists_prod_sec_nonzeroLocus
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_ae.hex_c0.Thm_GlobalTheory_mem_finset_biInf_opens_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.PointInterp
variable {k : Type} [Field k] {X Y : Scheme.{0}}
namespace GlobalTheory.PointInterp
theorem _root_.solution : ∀ (k : Type) [Field k] [IsAlgClosed k] (A : Over (Sp k)) [GrpObj A], IsAbelianScheme A → IsProjBy A.hom → ∃ L : LB A.left, L.IsLB ∧ Triv (LB.LinComb L (K := Fin 2) ![(GrpObj.inv : A ⟶ A).left, 𝟙 A.left] ![1, -1]) ∧ ∀ (r : ℕ) (p : Fin r → (𝟙_ (Over (Sp k)) ⟶ A)), Function.Injective p → ∀ m : ℕ, r ≤ m → ∃ s : Fin r → LB.Sec (pw L m), ∀ i j, (⊤ ≤ (p j).left ⁻¹ᵁ nonzeroLocus (s i) ↔ i = j) := by
  intro k _ _ A _ _ ⟨H, hH, n, s, hs⟩
  let φ : Fin 2 → (A.left ⟶ A.left) := ![𝟙 A.left, (GrpObj.inv : A ⟶ A).left]
  have hL : (LB.LinComb H φ (fun _ => 1)).IsLB := LB.isLB_linComb hH _ _
  refine ⟨LB.LinComb H φ (fun _ => 1), hL, ?_, fun r p hp m hm => ?_⟩
  · refine PrimNorm.hasGen_nested hH φ _ _ _ ?_
    have e : (GrpObj.inv : A ⟶ A).left ≫ (GrpObj.inv : A ⟶ A).left = 𝟙 A.left := by
      rw [← Over.comp_left, GrpObj.inv_comp_inv, Over.id_left]
    simp only [Fin.prod_univ_two, φ, Matrix.cons_val_zero, Matrix.cons_val_one, Category.comp_id, e,
      Category.id_comp, zpow_one, zpow_neg]
    rw [mul_comm (PrimNorm.cls H (𝟙 A.left)), mul_inv_cancel]
  · let z : Spec (CommRingCat.of k) := (default : PrimeSpectrum k)
    let P : Fin r → (Spec (CommRingCat.of k) ⟶ A.left) := fun i => (p i).left
    have hP : ∀ i, P i ≫ A.hom = 𝟙 _ := fun i => Over.w (p i)
    have hcov : ∀ x : A.left, ∃ σ : LB.Sec H, x ∈ nonzeroLocus σ := fun x => by
      obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.1
        (show x ∈ ⨆ i, nonzeroLocus (s i) by rw [hs.1]; trivial)
      exact ⟨s a, ha⟩

    have hsep : ∀ (i : Fin r) (t : Fin m), ∃ σ : LB.Sec H, P i z ∈ nonzeroLocus σ ∧
        ∀ j : Fin r, (j : ℕ) = t → i ≠ j → P j z ∉ nonzeroLocus σ := fun i t => by
      by_cases h : ∃ j : Fin r, (j : ℕ) = t ∧ i ≠ j
      · obtain ⟨j, hj, hij⟩ := h
        obtain ⟨σ, h₁, h₂⟩ := exists_separating A.hom hH hs (P i) (P j) (hP i) (hP j)
          fun e => hij (hp (Over.OverMorphism.ext e))
        refine ⟨σ, (top_le_iff _ _ z).1 h₁, fun j' hj' _ h => ?_⟩
        obtain rfl : j' = j := Fin.ext (hj'.trans hj.symm)
        exact h₂ ((top_le_iff _ _ z).2 h)
      · obtain ⟨σ, hσ⟩ := hcov (P i z)
        exact ⟨σ, hσ, fun j hj hij _ => h ⟨j, hj, hij⟩⟩
    choose σ hσ hσ' using hsep
    choose τ hτ using fun i => hcov (φ 1 (P i z))
    have hprod : ∀ i : Fin r, ∃ u : LB.Sec (pw (LB.LinComb H φ (fun _ => 1)) m),
        nonzeroLocus u = ⨅ t ∈ (Finset.univ : Finset (Fin m)),
          nonzeroLocus (BoxSection.prodSec H φ ![σ i t, τ i]) := fun i => by
      have h := exists_prod_sec_nonzeroLocus _ _ _ (fun t => BoxSection.prodSec H φ ![σ i t, τ i])
        (Finset.univ : Finset (Fin m)) hL
      obtain ⟨u, -, hu⟩ := h
      have hc : ((Finset.univ : Finset (Fin m)).card : ℤ) = (m : ℤ) := by simp
      revert u
      rw [hc]
      exact fun u hu => ⟨u, hu⟩
    choose u hu using hprod
    refine ⟨u, fun i j => ?_⟩
    refine (top_le_iff (P j) _ z).trans ?_
    rw [hu, mem_finset_biInf_opens_iff]
    constructor
    · intro h
      by_contra hij
      exact hσ' i ⟨j, j.2.trans_le hm⟩ j rfl hij
        (mem_nonzeroLocus_of_prodSec H φ _ _ (h ⟨j, j.2.trans_le hm⟩ (Finset.mem_univ _)) 0)
    · rintro rfl t -
      refine BoxSection.mem_nonzeroLocus_prodSec H φ _ _ fun l => ?_
      fin_cases l
      exacts [hσ i t, hτ i]
end GlobalTheory.PointInterp
