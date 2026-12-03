-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeBound.heckeEigenvector_whittaker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:35:10.237313+00:00
-- url     : https://prove2.me/submissions/f48ece63-ca4c-44c0-923b-ca817cd95d1f

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_cf.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvMulMemIntegralGLOfMem
import Theorems.hex_bf.hex_03.Thm_GlobalTheory_CompanionTheory_SatakeBound_integral_minusculeHecke_form
import Theorems.hex_1a.hex_ee.Thm_GlobalTheory_CompanionTheory_SatakeBound_integral_centralHecke_form
import Theorems.hex_fe.hex_60.Thm_GlobalTheory_CompanionTheory_SatakeBound_rho_torusPow_neg_one
import Theorems.hex_8a.hex_16.Thm_GlobalTheory_CompanionTheory_SatakeBound_evalAt_esymmL_self_mul
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_4b.hex_a3.Thm_GroundTheory_Automorphic_Spherical_eigenSubalgebra_eq_top
import Theorems.hex_9f.hex_87.Thm_GroundTheory_Automorphic_Spherical_eq_smul_sphericalWhittaker
import Theorems.hex_f6.hex_fb.Thm_GroundTheory_Automorphic_Spherical_evalAt_satakeTransform_minusculeHecke
import Theorems.hex_4d.hex_41.Thm_GroundTheory_Automorphic_Spherical_satakeTransform_centralHecke
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra PositivityTheory.JacquetShalikaLocal
open ValuativeRel (valuation)
open scoped ValuativeRel Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
namespace GlobalTheory.CompanionTheory.SatakeBound
theorem _root_.solution : L7 := by
  unfold L7
  intro F _ _ _ _ ψ hψ n V _ _ ρ v z hv l hl g
  borelize (GL (Fin n) F)
  let μ : Measure (GL (Fin n) F) := Measure.haar
  obtain ⟨hK, hT⟩ := hv
  set W : GL (Fin n) F → ℂ := fun g => l (ρ g v) with hW
  have hWN : ∀ u ∈ unipotent F n, ∀ g, W (u * g) = Whittaker.psiN ψ u * W g := by
    intro u hu g
    simp only [hW, map_mul, Module.End.mul_apply]
    exact hl u hu _
  have hWK : ∀ g, ∀ k ∈ integralGL F n, W (g * k) = W g := by
    intro g k hk
    simp only [hW, map_mul, Module.End.mul_apply, hK k hk]
  have hTm : ∀ r ≤ n, minusculeHecke μ r ∈ eigenSubalgebra μ z W hWK := by
    intro r hr g
    change ∫ x, (minusculeHecke μ r : HeckeAlgebra μ) x * l (ρ (g * x) v) ∂μ = _ * l (ρ g v)
    rw [integral_minusculeHecke_form ρ hK l r (hT r hr) g,
      evalAt_satakeTransform_minusculeHecke z hr]
    ring
  have hen : evalAt z (esymmL n n) ≠ 0 := left_ne_zero_of_mul_eq_one (evalAt_esymmL_self_mul z)
  have hcen : ρ (torusPow F n (fun _ => -1)) v = (evalAt z (esymmL n n))⁻¹ • v := by
    refine rho_torusPow_neg_one ρ hK hen ?_
    have := hT n le_rfl
    simpa using this
  have hc : centralHecke μ ∈ eigenSubalgebra μ z W hWK := by
    intro g
    rw [integral_centralHecke_form hWK g, satakeTransform_centralHecke, map_smul, smul_eq_mul]
    simp only [hW, map_mul, Module.End.mul_apply, hcen, map_smul, smul_eq_mul]
    rw [inv_eq_of_mul_eq_one_right (evalAt_esymmL_self_mul z)]
    ring
  have htop := eigenSubalgebra_eq_top z hWK hTm hc
  have heig : ∀ (h : SphericalHecke μ (F := F) (n := n)) (g : GL (Fin n) F),
      ∫ x, (h : HeckeAlgebra μ) x * W (g * x) ∂μ = evalAt z (satakeTransform μ h) * W g := by
    intro h g
    have hmem : h ∈ eigenSubalgebra μ z W hWK := by
      rw [htop]
      exact Algebra.mem_top
    exact hmem g
  have := eq_smul_sphericalWhittaker hψ.1 hψ.2.1 z hWN hWK heig g
  simpa [hW] using this
end GlobalTheory.CompanionTheory.SatakeBound
