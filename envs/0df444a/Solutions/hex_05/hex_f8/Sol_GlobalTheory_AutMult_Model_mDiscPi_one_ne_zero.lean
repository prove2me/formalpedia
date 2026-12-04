-- Prove2me | solution 1 for GlobalTheory.AutMult.Model.mDiscPi_one_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T16:20:34.222766+00:00
-- url     : https://prove2.me/submissions/b4d697f8-b0b7-4976-8c8e-2a17a1cb33c5

import Mathlib
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfAutomorphicEmbedding
import Definitions.hex_aa.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstantOneNotCuspidalOfIsotropic
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Theorems.hex_ad.hex_4f.Thm_GlobalTheory_AutMult_Model_multTensorPi_one_ne_zero
import Theorems.hex_ae.hex_46.Thm_GlobalTheory_AutMult_Model_right_regular_constant_one
import Theorems.hex_64.hex_29.Thm_GlobalTheory_AutomorphicL2Unitary_isIrredSubrep_const
import Theorems.hex_6a.hex_6e.Thm_GlobalTheory_Cusp_Model_constant_one_L2_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta MeasureTheory NumberField Filter GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.AdelicU GlobalTheory.Cusp
open GlobalTheory.Mem.Th GlobalTheory.Cusp.Model GlobalTheory.CuspDecay.Model
open scoped ComplexConjugate InnerProductSpace
open GlobalTheory GlobalTheory.AutMult GlobalTheory.AutMult.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D} (μ : Measure (GA D V)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  {χ : GA D V →* Circle}
namespace GlobalTheory.AutMult.Model
theorem _root_.solution :
    mDiscPi V μ (Hs := fun _ => ℂ) (Representation.trivial ℂ (GfC V) ℂ) (fun _ => charRep 1) ≠ 0 := by
  classical
  exact multTensorPi_one_ne_zero _ _ (isIrredSubrep_const.le_disc (Submodule.mem_span_singleton_self _))
    (right_regular_constant_one μ) (constant_one_L2_ne_zero μ)
end GlobalTheory.AutMult.Model
