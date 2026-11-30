-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_IsLattice_equiv_9b5710ab838f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:28:39.802033+00:00
-- url     : https://prove2.me/submissions/da32fab1-f707-4e6a-bc35-508778ac8edf

import Mathlib
import Definitions.hex_1b.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Statements
import Definitions.hex_ef.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_IsClosedUnitaryOfComplex
import Definitions.hex_0c.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_StDualIndexFinite
import Definitions.hex_da.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_DivisionPairOfAdelicFormsFaceColumnsData
import Theorems.hex_4a.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_mem_latOf_caac081535b1
import Theorems.hex_af.hex_31.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_exists_latOf_0ef0cf1193a2
import Theorems.hex_75.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_coe_latOf_8f0c86bba272
import Theorems.hex_8a.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_HermitianSpaceComparison_latOf_eq_map_31d71975b065
import Theorems.hex_e5.hex_19.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory
open scoped ENNReal ComplexOrder Pointwise
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} {E : Type} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E] [IsTotallyReal F] [IsTotallyComplex E]
variable [IsCMField E]
variable {W : Type*} [AddCommGroup W] [Module E W] {N : ℕ}
variable (h : HermitianForm F E W) (v : Basis (Fin N) E W)
variable {h v}
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
namespace IsLattice
theorem _root_.solution :
    (∀ L : Submodule (𝓞 E) (Fin N → E),
      FiniteCovolume.IsLattice E (latOf v L) ↔ IndefiniteRowSideFullHecke.FiniteCovolume.IsLattice L) ∧
    ∀ La : AddSubgroup W, FiniteCovolume.IsLattice E La →
      ∃ L : Submodule (𝓞 E) (Fin N → E), latOf v L = La := by
  refine ⟨fun L => ?_, fun La hLa => exists_latOf hLa.smul_mem⟩
  have hfg : (latOf v L).FG ↔ L.FG := by
    rw [latOf_eq_map, ← Submodule.fg_iff_addSubgroup_fg]
    exact (Submodule.fg_map_iff ((((v.equivFun.symm : (Fin N → E) ≃ₗ[E] W) :
      (Fin N → E) →ₗ[E] W).restrictScalars ℤ)) (fun a b hab => v.equivFun.symm.injective hab)).trans
      (Submodule.FG.restrictScalars_iff (R := ℤ) (A := 𝓞 E) (S := L))
  have hspan : Submodule.span E (latOf v L : Set W) = ⊤ ↔
      Submodule.span E (L : Set (Fin N → E)) = ⊤ := by
    rw [coe_latOf]
    change Submodule.span E (((v.equivFun.symm : (Fin N → E) ≃ₗ[E] W) : (Fin N → E) →ₗ[E] W) ''
      (L : Set (Fin N → E))) = ⊤ ↔ _
    rw [Submodule.span_image, Submodule.map_eq_top_iff]
  have hsmul : ∀ (a : 𝓞 E) (x : W), x ∈ latOf v L → (a : E) • x ∈ latOf v L := by
    intro a x hx
    rw [mem_latOf, map_smul]
    exact L.smul_mem a hx
  constructor
  · intro hL
    exact ⟨hfg.1 hL.fg, hspan.1 hL.span_eq_top⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hsmul, hfg.2 h1, hspan.2 h2⟩
end IsLattice
end GroundTheory.Heights₂.Heights.FiniteCovolume.HermitianSpaceComparison
