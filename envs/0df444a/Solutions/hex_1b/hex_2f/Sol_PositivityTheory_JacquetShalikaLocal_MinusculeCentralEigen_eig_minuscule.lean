-- Prove2me | solution 1 for PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen.eig_minuscule
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:52:35.759421+00:00
-- url     : https://prove2.me/submissions/5e467b8d-0d55-4537-92b8-90313f36c238

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_a7.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_MinusculeCentralEigen
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_ab.hex_04.Thm_GroundTheory_Automorphic_GLnLocal_isCompact_integralGL
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_f6.hex_fb.Thm_GroundTheory_Automorphic_Spherical_evalAt_satakeTransform_minusculeHecke
import Theorems.hex_93.hex_92.Thm_GroundTheory_Automorphic_Spherical_minusculeHecke_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_41.hex_c3.Thm_GroundTheory_Automorphic_integral_eq_smul_finsum_coset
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
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra
open scoped ValuativeRel Pointwise
open PositivityTheory PositivityTheory.JacquetShalikaLocal
open PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
theorem _root_.solution (ρ : Representation ℂ (GL (Fin n) F) V) (v : V) (z : Fin n → ℂˣ)
    (h : Heig ρ v z) (l : V →ₗ[ℂ] ℂ) {r : ℕ} (hr : r ≤ n) (g : GL (Fin n) F) :
    ∫ x, (minusculeHecke μ r : HeckeAlgebra μ) x * l (ρ (g * x) v) ∂μ =
      evalAt z (satakeTransform μ (minusculeHecke μ r)) * l (ρ g v) := by
  set W : GL (Fin n) F → ℂ := fun y => l (ρ y v) with hW
  have hWK : ∀ y, ∀ k ∈ integralGL F n, W (y * k) = W y := by
    intro y k hk
    simp only [hW, map_mul, Module.End.mul_apply, h.1 k hk]
  set Φ : GL (Fin n) F → ℂ := fun x => (minusculeHecke μ r : HeckeAlgebra μ) x * W (g * x) with hΦ
  have hcs : HasCompactSupport Φ := by
    refine HasCompactSupport.intro (isCompact_minusculeSet r) fun x hx => ?_
    simp only [hΦ, minusculeHecke_apply, Set.indicator_of_notMem hx, zero_mul]
  have hK : ∀ x, ∀ k ∈ integralOpen F n, Φ (x * k) = Φ x := by
    intro x k hk
    simp only [hΦ]
    rw [(HeckeAlgebraLevel.val_mem _ _ (minusculeHecke μ r) k hk x).2, ← mul_assoc, hWK _ k hk]
  change ∫ x, Φ x ∂μ = _
  rw [integral_eq_smul_finsum_coset μ (integralOpen F n) (isCompact_integralGL F n) hcs hK,
    Complex.real_smul, evalAt_satakeTransform_minusculeHecke z hr]
  change _ * (∑ᶠ x : GL (Fin n) F ⧸ integralGL F n, Φ x.out) = _
  set Ψ : GL (Fin n) F ⧸ integralGL F n → V :=
    fun c => (minusculeSet F n r).indicator (fun _ => (1 : ℂ)) c.out • ρ c.out v with hΨ
  have hΦΨ : ∀ c : GL (Fin n) F ⧸ integralGL F n, Φ c.out = (l ∘ₗ ρ g) (Ψ c) := by
    intro c
    simp only [hΦ, hΨ, hW, minusculeHecke_apply, LinearMap.comp_apply, map_smul, smul_eq_mul, map_mul,
      Module.End.mul_apply]
  have hfin : (Function.support Ψ).Finite := by
    have hc : HasCompactSupport ((minusculeSet F n r).indicator (fun _ => (1 : ℂ))) :=
      (minusculeHecke μ r : HeckeAlgebra μ).mem.2
    have hfin' : (QuotientGroup.mk '' tsupport ((minusculeSet F n r).indicator (fun _ => (1 : ℂ))) :
        Set (GL (Fin n) F ⧸ integralGL F n)).Finite := finite_image_mk_tsupport (integralOpen F n) hc
    refine hfin'.subset fun c hc' => ?_
    refine ⟨c.out, subset_tsupport _ fun h0 => hc' ?_, QuotientGroup.out_eq' c⟩
    simp only [hΨ]
    rw [h0, zero_smul]
  simp only [hΦΨ]
  rw [← map_finsum _ hfin, hΨ, h.2 r hr, map_smul, smul_eq_mul]
  simp only [LinearMap.comp_apply]
  rw [show ((integralOpen F n : Set (GL (Fin n) F))) = (integralGL F n : Set (GL (Fin n) F)) from rfl]
  ring
end PositivityTheory.JacquetShalikaLocal.MinusculeCentralEigen
