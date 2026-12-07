-- Prove2me | solution 1 for GlobalTheory.MixPer.JacHom.symplOH_mt_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T21:08:33.63579+00:00
-- url     : https://prove2.me/submissions/576fc541-1fda-46a5-9882-40d22217b79e

import Mathlib
import Definitions.hex_1b.hex_34.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittSmallGroupEmbeddingMemPointwiseStabilizerIso
import Definitions.hex_71.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobiActionTargetFlagUnipotentHomEquivariant
import Theorems.hex_d6.hex_e5.Thm_GlobalTheory_MixPer_JacHom_symplOH_mt
import Theorems.hex_ba.hex_ed.Thm_GlobalTheory_BesselChar_mt_inv_mul
import Theorems.hex_a9.hex_0a.Thm_GlobalTheory_MixModel_mt_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.MixModel GlobalTheory.MixPer
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MixPer GlobalTheory.MixPer.JacHom
variable {D : D7}
variable {S T : HSp D}
namespace GlobalTheory.MixPer.JacHom
theorem _root_.solution (g : GA D T) (x v : WO S T) : symplOH S T x (mt T g ⬝ v) = symplOH S T (mt T g⁻¹ ⬝ x) v := by
  rw [← symplOH_mt g⁻¹ x (mt T g ⬝ v), ← Matrix.mul_assoc, mt_inv_mul, Matrix.one_mul]
end GlobalTheory.MixPer.JacHom
