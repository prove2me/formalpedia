-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.twVec_mul_center
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T08:27:49.496924+00:00
-- url     : https://prove2.me/submissions/838eecce-4830-439d-9aed-00571647e3e3

import Mathlib
import Definitions.hex_51.hex_eb.Def_GroundTheory_AutomorphicForms_CuspidalSplittingCoeff
import Definitions.hex_bd.hex_39.Def_GroundTheory_AutomorphicForms_CuspidalSplittingPositivity
import Theorems.hex_62.hex_45.Thm_GroundTheory_Automorphic_Parabolic_HasCentralChar_ne_zero
import Theorems.hex_1d.hex_a5.Thm_GroundTheory_Automorphic_Parabolic_normChar_pos
import Theorems.hex_aa.hex_49.Thm_GroundTheory_Automorphic_Parabolic_normChar_mul
import Theorems.hex_c4.hex_c5.Thm_GroundTheory_Automorphic_Parabolic_normChar_of_mem_center

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Function Topology ComplexConjugate
open scoped Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable {V : Type*} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ (GL (Fin n) F) V}
  {ω : GL (Fin n) F → ℂ} {K : Subgroup (GL (Fin n) F)} {f : Module.Dual ℂ V}
variable (hωπ : HasCentralChar π ω) {v : V} (hv : v ≠ 0)
include hωπ hv
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (x : V) (g : GL (Fin n) F) {z : GL (Fin n) F}
    (hz : z ∈ Subgroup.center (GL (Fin n) F)) :
    twVec π ω x (g * z) = (ω z / (‖ω z‖ : ℂ)) • twVec π ω x g := by
  unfold twVec
  have hnz : (‖ω z‖ : ℂ) ≠ 0 := by
    exact_mod_cast (norm_pos_iff.2 (hωπ.ne_zero hv hz)).ne'
  have hθ : (normChar ω g : ℂ) ≠ 0 := by exact_mod_cast (normChar_pos hωπ hv g).ne'
  rw [map_mul, Module.End.mul_apply, hωπ z hz, map_smul, smul_smul, smul_smul,
    normChar_mul hωπ hv, normChar_of_mem_center hωπ hv hz]
  congr 1
  push_cast
  field_simp
end GroundTheory.Automorphic.Parabolic
