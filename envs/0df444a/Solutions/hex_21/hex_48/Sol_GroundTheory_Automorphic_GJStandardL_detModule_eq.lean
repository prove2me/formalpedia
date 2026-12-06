-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.detModule_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:33:09.968671+00:00
-- url     : https://prove2.me/submissions/79660e87-ee36-4d04-9a3e-6ca2076fe31d

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Definitions.hex_38.hex_b6.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLBump
import Definitions.hex_fd.hex_a4.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLEuler
import Theorems.hex_ea.hex_7e.Thm_GroundTheory_Automorphic_GJStandardL_absDet_localComp
import Theorems.hex_b0.hex_03.Thm_GroundTheory_Automorphic_GJStandardL_archAbsDet_archComp
import Theorems.hex_43.hex_6d.Thm_GroundTheory_Global_IdeleGroup_ideleModule_eq
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField IsDedekindDomain Topology Filter Set
open scoped NumberField.AdeleRing RestrictedProduct
namespace GroundTheory.Automorphic
noncomputable section
namespace AdelicGLn
variable (K : Type*) [Field K] [NumberField K] (n : ℕ)
end AdelicGLn
end
end GroundTheory.Automorphic
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical ENNReal NNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (g : AdelicGLn.AdelicGL K n) :
    (Reduction.detModule K n g : ℝ) = archAbsDet (archComp K n g) * ∏ᶠ v, absDet (localComp n v g) := by
  rw [archAbsDet_archComp]
  simp_rw [absDet_localComp]
  show (GroundTheory.Global.IdeleGroup.ideleModule K (AdelicGLn.det K n g) : ℝ) = _
  rw [GroundTheory.Global.IdeleGroup.ideleModule_eq, AdelicGLn.coe_det]
