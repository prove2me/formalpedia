-- Prove2me | solution 1 for GlobalTheory.blockFieldPairProjections.single_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:58:08.872261+00:00
-- url     : https://prove2.me/submissions/d7426b2b-8f10-4571-835c-1b01b3e6b129

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.blockFieldPairProjections
open NumberField IsDedekindDomain ReciprocityTheory.Aut TensorProduct
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L
namespace GlobalTheory.blockFieldPairProjections
theorem _root_.solution (v : HeightOneSpectrum (𝓞 L⁺)) (N : ℕ) (a : v.adicCompletion L⁺) :
    single v (N * a) = N • single v a := by
  refine FiniteAdeleRing.ext _ fun u => ?_
  have : (N • single v a) u = N • single v a u := map_nsmul (evalAt L u) N _
  rw [this]
  by_cases hu : u = v
  · subst hu; rw [single_self, single_self, nsmul_eq_mul]
  · rw [single_ne hu, single_ne hu, smul_zero]
end GlobalTheory.blockFieldPairProjections
