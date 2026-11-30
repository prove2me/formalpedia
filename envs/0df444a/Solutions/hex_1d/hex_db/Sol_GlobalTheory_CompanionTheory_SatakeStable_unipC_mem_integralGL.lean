-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SatakeStable.unipC_mem_integralGL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:52:33.964159+00:00
-- url     : https://prove2.me/submissions/61556cb0-939b-4f70-b310-095d69c3f935

import Mathlib
import Definitions.hex_18.hex_02.Def_Development_WeilBound_CoreStatements_PublishedTheorems_JacquetShalikaBound_FormQuasiInvariantMirabolic
import Definitions.hex_fb.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnipCMemIntegralGL
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_8d.hex_63.Thm_GroundTheory_Automorphic_Spherical_cMat_mem
import Theorems.hex_7b.hex_80.Thm_GroundTheory_Automorphic_Spherical_coe_unipC
import Theorems.hex_ec.hex_8d.Thm_GroundTheory_Automorphic_Spherical_mem_integralGL_of_forall_mem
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
  GroundTheory.Automorphic.Spherical PositivityTheory.JacquetShalikaLocal
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatakeStable
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
attribute [local instance] GlobalTheory.CompanionTheory.SatakeStable.fintypeResidueStable
namespace GlobalTheory.CompanionTheory.SatakeStable
theorem _root_.solution (S : Finset (Fin n)) (c : Pairs S → 𝓀[F]) :
    unipC S c ∈ integralGL F n := by
  apply GroundTheory.Automorphic.Spherical.mem_integralGL_of_forall_mem
  · intro i j
    rw [GroundTheory.Automorphic.Spherical.coe_unipC, Matrix.add_apply]
    refine add_mem ?_ (GroundTheory.Automorphic.Spherical.cMat_mem c i j)
    by_cases h : i = j
    · subst h; rw [Matrix.one_apply_eq]; exact one_mem _
    · rw [Matrix.one_apply_ne h]; exact zero_mem _
  · have hdet : (↑(unipC (F := F) S c) : Matrix (Fin n) (Fin n) F).det = 1 := by
      rw [GroundTheory.Automorphic.Spherical.coe_unipC, Matrix.det_of_upperTriangular]
      · apply Finset.prod_eq_one
        intro i _
        rw [Matrix.add_apply, Matrix.one_apply_eq,
          GroundTheory.Automorphic.Spherical.cMat_apply_of_not c (by simp), add_zero]
      · intro i j hij
        have hij' : j < i := hij
        have hne : i ≠ j := fun h => by subst h; exact lt_irrefl _ hij'
        show (1 : Matrix (Fin n) (Fin n) F) i j + cMat S c i j = 0
        rw [Matrix.one_apply_ne hne,
          GroundTheory.Automorphic.Spherical.cMat_apply_of_not (i := i) (j := j) c (by
            rintro ⟨-, -, h⟩; exact absurd h (not_lt.mpr hij'.le)), add_zero]
    rw [hdet, map_one]
end GlobalTheory.CompanionTheory.SatakeStable
