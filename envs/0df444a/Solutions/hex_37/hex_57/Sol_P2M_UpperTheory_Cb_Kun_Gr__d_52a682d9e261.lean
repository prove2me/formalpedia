-- Prove2me | solution 1 for P2M_UpperTheory_Cb_Kun_Gr__d_52a682d9e261
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:37:53.033124+00:00
-- url     : https://prove2.me/submissions/1dd54a19-525b-41f7-a58c-a8c5bf824f6b

import Mathlib
import Definitions.hex_f5.hex_68.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BicechC
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechAndTotalDifferentialAdditiveSquareZero
import Definitions.hex_b6.hex_b2.Def_Development_AutomorphicArithmetic_Foundations_EtaleClopenDescent_BicechCohomologyKunnethDecomposition
import Theorems.hex_a1.hex_e4.Thm_P2M_UpperTheory_Cb_Kun_Gr_ext__d07cda7f2ec2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.PD
open scoped TensorProduct
open UpperTheory UpperTheory.Cb UpperTheory.Cb.Kun
variable {k : Type} [Field k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
open UpperTheory.Cb.Kun.Gr
variable (G : Gr k V)
namespace UpperTheory.Cb.Kun.Gr
theorem _root_.solution (a : V) : G.σ (G.d a) = - G.d (G.σ a) := by
  refine G.ext' (X := G.σ ∘ₗ G.d) (Y := -(G.d ∘ₗ G.σ)) (fun c a => ?_) a
  simp only [LinearMap.comp_apply, LinearMap.neg_apply, G.σπ, map_zsmul, G.dπ, pow_succ]
  simp
end UpperTheory.Cb.Kun.Gr
