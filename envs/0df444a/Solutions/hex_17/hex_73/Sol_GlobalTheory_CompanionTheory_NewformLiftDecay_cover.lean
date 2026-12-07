-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftDecay.cover
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:32.95988+00:00
-- url     : https://prove2.me/submissions/c4850b5b-1799-4c62-8860-6ad18e19abf8

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_55.hex_f2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftRapidDecay
import Theorems.hex_69.hex_eb.Thm_GlobalTheory_CompanionTheory_NewformLiftDecay_exists_pos_coset
import Theorems.hex_6f.hex_db.Thm_GroundTheory_Automorphic_AdelicGLn_isCompact_integralFiniteGL
import Theorems.hex_1c.hex_b6.Thm_GroundTheory_Automorphic_GL2Classical_isOpen_Gamma0Level
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt)
open GroundTheory.Automorphic.GL2Classical
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open GroundTheory.Automorphic.AdelicGLn (integralFiniteGL FiniteAdelicGL prodEquiv)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate MatrixGroups ModularForm
open Ad3 Ad3.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftDecay
namespace GlobalTheory.CompanionTheory.NewformLiftDecay
theorem _root_.solution (N : ℕ) [NeZero N] (hf : FiniteAdelicGL ℚ 2) :
    ∃ S : Finset (GL (Fin 2) ℚ), (∀ γ ∈ S, 0 < (γ.det.val : ℚ)) ∧ ∀ y ∈ integralFiniteGL ℚ 2,
      ∃ γ ∈ S, ∃ u ∈ Gamma0Level N, y * hf = GroundTheory.Automorphic.AdelicGLn.finiteDiagonal ℚ 2 γ * u := by
  classical
  have hK : IsCompact ((fun y => y * hf) '' (integralFiniteGL ℚ 2 : Set (FiniteAdelicGL ℚ 2))) :=
    (GroundTheory.Automorphic.AdelicGLn.isCompact_integralFiniteGL ℚ 2).image (continuous_id.mul continuous_const)
  let U : {γ : GL (Fin 2) ℚ // 0 < (γ.det.val : ℚ)} → Set (FiniteAdelicGL ℚ 2) := fun γ =>
    {g | (GroundTheory.Automorphic.AdelicGLn.finiteDiagonal ℚ 2 γ.1)⁻¹ * g ∈ Gamma0Level N}
  have hU : ∀ γ, IsOpen (U γ) := fun γ =>
    (isOpen_Gamma0Level N).preimage (continuous_const.mul continuous_id)
  have hcov : ((fun y => y * hf) '' (integralFiniteGL ℚ 2 : Set (FiniteAdelicGL ℚ 2))) ⊆ ⋃ γ, U γ := by
    intro g _
    obtain ⟨γ, h1, h2⟩ := exists_pos_coset N g
    exact Set.mem_iUnion.2 ⟨⟨γ, h1⟩, h2⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U hU hcov
  refine ⟨t.image Subtype.val, ?_, ?_⟩
  · intro γ hγ
    obtain ⟨γ', _, rfl⟩ := Finset.mem_image.1 hγ
    exact γ'.2
  · intro y hy
    obtain ⟨γ, hγ, hyγ⟩ := Set.mem_iUnion₂.1 (ht ⟨y, hy, rfl⟩)
    exact ⟨γ.1, Finset.mem_image_of_mem _ hγ, _, hyγ, by rw [mul_inv_cancel_left]⟩
end GlobalTheory.CompanionTheory.NewformLiftDecay
