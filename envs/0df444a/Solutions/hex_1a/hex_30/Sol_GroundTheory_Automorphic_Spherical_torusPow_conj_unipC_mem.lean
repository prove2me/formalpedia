-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.torusPow_conj_unipC_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T15:47:01.657722+00:00
-- url     : https://prove2.me/submissions/11b91c51-a80a-4160-9afd-c72488b5c58a

import Mathlib
import Definitions.hex_e1.hex_8d.Def_GroundTheory_AutomorphicForms_MacdonaldAlternant
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_14.hex_6f.Def_GroundTheory_AutomorphicForms_AffineBruhat
import Definitions.hex_7d.hex_11.Def_GroundTheory_AutomorphicForms_MeasuresGL
import Definitions.hex_a6.hex_f9.Def_GroundTheory_AutomorphicForms_MacdonaldHecke
import Theorems.hex_fe.hex_32.Thm_GroundTheory_Automorphic_Spherical_torusPow_mul_mul_neg_apply
import Theorems.hex_ac.hex_c1.Thm_GroundTheory_Automorphic_Iwasawa_diagGL_mul_mul_inv_mem_unipotent
import Theorems.hex_2e.hex_8d.Thm_GroundTheory_Automorphic_Iwasawa_mem_unipotent_inf_integralGL_iff
import Theorems.hex_d1.hex_a4.Thm_GroundTheory_Automorphic_Iwasawa_torusPow_neg
import Theorems.hex_8d.hex_63.Thm_GroundTheory_Automorphic_Spherical_cMat_mem
import Theorems.hex_7b.hex_80.Thm_GroundTheory_Automorphic_Spherical_coe_unipC
import Theorems.hex_ca.hex_f5.Thm_GroundTheory_Automorphic_Spherical_unipC_mem_unipotent
import Theorems.hex_ce.hex_b9.Thm_GroundTheory_Automorphic_Spherical_zpow_mem_of_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Spherical
open MeasureTheory Matrix GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra Finset
open scoped ValuativeRel Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
local notation "π" => (GLnLocal.uniformizer F : F)
attribute [local instance] GroundTheory.Automorphic.Spherical.fintypeResidue
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {l : Fin n → ℤ} (hl : Antitone l) (S : Finset (Fin n))
    (c : Pairs S → 𝓀[F]) :
    torusPow F n l * unipC S c * torusPow F n (-l) ∈ unipotent F n ⊓ integralGL F n := by
  rw [mem_unipotent_inf_integralGL_iff]
  have hN : torusPow F n l * unipC S c * torusPow F n (-l) ∈ unipotent F n := by
    rw [torusPow_neg, torusPow]
    exact diagGL_mul_mul_inv_mem_unipotent F n (unipC_mem_unipotent S c) _
  refine ⟨hN, fun a b => ?_⟩
  by_cases hab : a ≤ b
  · rw [torusPow_mul_mul_neg_apply]
    refine Subring.mul_mem _ (zpow_mem_of_nonneg (by linarith [hl hab])) ?_
    rw [coe_unipC, Matrix.add_apply]
    refine Subring.add_mem _ ?_ (cMat_mem c a b)
    rw [Matrix.one_apply]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · rw [hN.1 (show id b < id a from lt_of_not_ge hab)]
    exact Subring.zero_mem _
end GroundTheory.Automorphic.Spherical
