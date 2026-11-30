-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_AdelicLatticeDictionary_proof_402567d28bfb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:49:51.448231+00:00
-- url     : https://prove2.me/submissions/ddc7a115-b482-4b3d-a0c9-d4960619f2da

import Mathlib
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
import Definitions.hex_5c.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicLatticeDictionary
import Theorems.hex_74.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isDIntegral_dictLattice_6c96acec170c
import Theorems.hex_ab.hex_12.Thm_GroundTheory_Automorphic_isUnit_det_gram
import Theorems.hex_da.hex_41.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_diagonal_mul_84cd6f76fb39
import Theorems.hex_9a.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_dictLattice_eq_iff_e1fd8129b5b6
import Theorems.hex_c2.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_isIntegral_pairE_a16e116adcb7
import Theorems.hex_d5.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_exists_int_smul_mem_coreLattice_of_dual_16918a64ba62
import Theorems.hex_3c.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isCompact_coreStabilizer_613bf9f106de
import Theorems.hex_90.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_isOpen_coreStabilizer_ea2c99b2b5be


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable [IsTotallyReal F] [IsTotallyComplex E]
namespace GroundTheory.Heights₂.Heights.FiniteCovolume
namespace AdelicLatticeDictionary
theorem _root_.solution (h : HermitianForm F E W) (v : Basis ι E W) :
    AdelicLatticeDictionary.Statement h v := by
  classical
  obtain ⟨d, hd0, hd⟩ := exists_int_isIntegral_pairE (Module.finBasis F E) (gram h.toSesq v)
  obtain ⟨m, hm0, hm⟩ := exists_int_smul_mem_coreLattice_of_dual (Module.finBasis F E)
    (isUnit_det_gram h v)
  exact ⟨coreStabilizer (Module.finBasis F E) (gram h.toSesq v), _,
    dictLattice (Module.finBasis F E) h v d,
    isCompact_coreStabilizer (Module.finBasis F E) _ (isUnit_det_gram h v),
    isOpen_coreStabilizer (Module.finBasis F E) _,
    fun g => isDIntegral_dictLattice (Module.finBasis F E) h v hd0 hd hm0 hm g,
    fun γ g => dictLattice_diagonal_mul d γ g,
    fun g g' => dictLattice_eq_iff hd0⟩
end AdelicLatticeDictionary
end GroundTheory.Heights₂.Heights.FiniteCovolume
