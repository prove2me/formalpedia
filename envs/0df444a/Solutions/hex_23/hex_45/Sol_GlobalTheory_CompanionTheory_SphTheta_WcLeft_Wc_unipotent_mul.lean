-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.WcLeft.Wc_unipotent_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:15:18.475784+00:00
-- url     : https://prove2.me/submissions/fed9f71e-cf1b-45a8-b8fe-b8470fe5619f

import Mathlib
import Definitions.hex_cb.hex_cd.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_RationalPrimesBelowPlaces
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_4d.hex_0d.Def_GroundTheory_AutomorphicForms_MacdonaldWhittaker
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusEntryLeMRow
import Definitions.hex_ae.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrdEqZeroOfModulusEqOne
import Definitions.hex_da.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RamifiedQuadraticExtensionUniformizer
import Theorems.hex_d8.hex_d3.Thm_GlobalTheory_CompanionTheory_SphTheta_WcLeft_det_mul_unipotent
import Theorems.hex_74.hex_bc.Thm_GlobalTheory_CompanionTheory_SphTheta_WcLeft_mRow_unipotent_mul
import Theorems.hex_0a.hex_63.Thm_GlobalTheory_CompanionTheory_SphTheta_WcLeft_xRow_unipotent_mul
import Theorems.hex_20.hex_20.Thm_GlobalTheory_CompanionTheory_SphTheta_InertAsm_Wc_eq
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.WcLeft
namespace GlobalTheory.CompanionTheory.SphTheta.WcLeft
theorem _root_.solution : ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F] [CharZero F] (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E] [MeasurableSpace E] [BorelSpace E] [Algebra F E] [ValuativeExtension F E], Module.finrank F E = 2 → Continuous (algebraMap F E) → GroundTheory.LocalField.ord (algebraMap F E (unifUnit F : F)) = 1 → ∀ (χ : AddChar F Circle) (η : Fˣ →* ℂˣ) (σ : E ≃ₐ[F] E) (c : Eˣ →* ℂˣ), Ad3.IsStd χ → IsUnramifiedChar c → ((∀ a, ((η a : ℂˣ) : ℂ) = GL2LocalData.nsg E (a : F)) ∧ IsUnramifiedChar η ∧ η * η = 1 ∧ GL2LocalData.nsg E (-1 : F) = 1) → (∀ (g : GL (Fin 2) F) (t : Eˣ), Algebra.norm F (t : E) = (g.val).det → GL2LocalData.rW χ σ (selfDualMeasure (GL2LocalData.chE E χ)) 1 (g.val 0 0 / (g.val).det) (g.val 0 1) (g.val 1 0 / (g.val).det) (g.val 1 1) (fun x => intInd (x * (t : E))) 1 = (((modulus (mRow g) : ℝ)⁻¹ : ℝ) : ℂ) * GL2LocalData.nsg E (mRow g) * (χ (xRow g) : ℂ) * intInd ((t : E) * algebraMap F E (mRow g)⁻¹)) → ∀ (u g : GL (Fin 2) F), u ∈ Iwasawa.unipotent F 2 → GL2LocalData.Wc χ σ (selfDualMeasure (GL2LocalData.chE E χ)) 1 c intInd (u * g) = (χ (u.val 0 1) : ℂ) * GL2LocalData.Wc χ σ (selfDualMeasure (GL2LocalData.chE E χ)) 1 c intInd g := by
  intro F _ _ _ _ _ _ _ E _ _ _ _ _ _ _ _ h2 _ _ χ η σ c hχ hc hη hform u g hu
  classical
  haveI : Fact (Module.finrank F E = 2) := ⟨h2⟩
  haveI : FiniteDimensional F E := Module.finite_of_finrank_pos (by omega)
  haveI : Algebra.IsSeparable F E := inferInstance
  have hdet := det_mul_unipotent hu g
  by_cases hg : ∃ t : Eˣ, Algebra.norm F (t : E) = (g.val).det
  · obtain ⟨t, ht⟩ := hg
    rw [InertAsm.Wc_eq hc hform (u * g) t (ht.trans hdet.symm), InertAsm.Wc_eq hc hform g t ht]
    unfold InertAsm.val
    rw [hdet, mRow_unipotent_mul hu g, xRow_unipotent_mul hu g, AddChar.map_add_eq_mul,
      Circle.coe_mul]
    ring
  · have hg' : ¬ ∃ t : Eˣ, Algebra.norm F (t : E) = ((u * g).val).det := by
      rw [hdet]; exact hg
    rw [GL2LocalData.Wc, GL2LocalData.Wc, dif_neg hg, dif_neg hg', mul_zero]
end GlobalTheory.CompanionTheory.SphTheta.WcLeft
