-- Prove2me | solution 2 for PositivityTheory.JacquetShalikaLocal.minuscule_eigenvalue
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:24:33.463444+00:00
-- url     : https://prove2.me/submissions/731c1ea4-dd47-44f1-b5f1-d232e32af015

import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_a7.hex_ad.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_MinusculeCentralEigen
import Theorems.hex_1b.hex_2f.Thm_PositivityTheory_JacquetShalikaLocal_MinusculeCentralEigen_eig_minuscule
import Theorems.hex_45.hex_e6.Thm_PositivityTheory_JacquetShalikaLocal_MinusculeCentralEigen_eig_central
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_4b.hex_a3.Thm_GroundTheory_Automorphic_Spherical_eigenSubalgebra_eq_top
import Theorems.hex_9f.hex_87.Thm_GroundTheory_Automorphic_Spherical_eq_smul_sphericalWhittaker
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
noncomputable section
open MeasureTheory Matrix GroundTheory.Automorphic GroundTheory.Automorphic.GLnLocal GroundTheory.Automorphic.Iwasawa
  GroundTheory.Automorphic.Spherical HeckeAlgebra
open scoped ValuativeRel Pointwise
open PositivityTheory PositivityTheory.JacquetShalikaLocal
open MinusculeCentralEigen
namespace PositivityTheory.JacquetShalikaLocal
theorem _root_.solution : L7 := by
  intro F _ _ _ _ ψ hψ n V _ _ ρ v z h l hl g
  borelize (GL (Fin n) F)
  have hWN : ∀ u ∈ unipotent F n, ∀ g, l (ρ (u * g) v) = Whittaker.psiN ψ u * l (ρ g v) := by
    intro u hu g
    rw [map_mul, Module.End.mul_apply, hl u hu]
  have hWK : ∀ g, ∀ k ∈ integralGL F n, l (ρ (g * k) v) = l (ρ g v) := by
    intro g k hk
    rw [map_mul, Module.End.mul_apply, h.1 k hk]
  have htop := eigenSubalgebra_eq_top (μ := (Measure.haar : Measure (GL (Fin n) F))) z (f := fun y => l (ρ y v)) hWK
    (fun r hr g => eig_minuscule ρ v z h l hr g) (fun g => eig_central ρ v z h l g)
  have heig : ∀ (k : SphericalHecke (Measure.haar : Measure (GL (Fin n) F)) (F := F) (n := n))
      (g : GL (Fin n) F), ∫ x, (k : HeckeAlgebra (Measure.haar : Measure (GL (Fin n) F))) x * l (ρ (g * x) v) ∂Measure.haar =
        evalAt z (satakeTransform _ k) * l (ρ g v) := by
    intro k
    have hmem : k ∈ eigenSubalgebra _ z (fun y => l (ρ y v)) hWK := by
      rw [htop]
      exact Algebra.mem_top
    exact hmem
  have := eq_smul_sphericalWhittaker hψ.1 hψ.2.1 z (W := fun y => l (ρ y v)) hWN hWK heig g
  simpa [map_one] using this
end PositivityTheory.JacquetShalikaLocal
