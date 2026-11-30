-- Prove2me | solution 1 for LateralTheory.EtaleFoundations.TensExPf.tens_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:37:30.567779+00:00
-- url     : https://prove2.me/submissions/d270221e-dce3-4996-90af-ec7eef383241

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_9d.hex_9b.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistTensorIsoOfGeneratorMapIso
import Definitions.hex_04.hex_18.Def_Development_EtaleCohomology_TateTwists_EtaleTateTwistMultiplicationTensorExistsOfComple
import Theorems.hex_cb.hex_e0.Thm_LateralTheory_EtaleFoundations_TensExPf_tens_summand_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.TensExPf
open LateralTheory.EtaleFoundations.TwMulPf
open scoped TensorProduct DirectSum
variable {R : Type} [CommRing R]
namespace LateralTheory.EtaleFoundations.TensExPf
theorem _root_.solution {A B : Shv R} {U : Scheme.{0}} {w : ℤ} (hw : w ≠ 0) (x : Tens (sgl A) (sgl B) U w) : x = 0 := by
  refine DirectSum.ext fun p => ?_
  rw [DirectSum.zero_apply]
  refine tens_summand_zero ?_ _
  have := p.2
  by_contra hc
  push Not at hc
  omega
end LateralTheory.EtaleFoundations.TensExPf
