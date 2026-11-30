-- Prove2me | solution 1 for GlobalTheory.TwMulOrder.tw_mul_order
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T22:02:35.957621+00:00
-- url     : https://prove2.me/submissions/4b549ed0-3dbf-4591-aa5f-18f0aacf51e8

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_c5.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionwiseTensorPresheafLocallyBijective
import Definitions.hex_43.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleToSheafifyLocallyBijectiveAndLift
import Definitions.hex_23.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistModuleFreeAndGeneratorSummand
import Definitions.hex_cc.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TateTwistGeneratorTmulOrderLocally
import Theorems.hex_9e.hex_cf.Thm_GlobalTheory_TwMulOrder_loc_bind
import Theorems.hex_cc.hex_ca.Thm_GlobalTheory_TwMulOrder_pgen_map
import Theorems.hex_ae.hex_ee.Thm_GlobalTheory_TwMulOrder_twGen_eq
import Theorems.hex_a7.hex_58.Thm_GlobalTheory_TwMulOrder_twGen_res
import Theorems.hex_4d.hex_aa.Thm_GlobalTheory_TwMulOrder_step_swap
import Theorems.hex_c3.hex_d9.Thm_GlobalTheory_EtC_tensor_loc_bij
import Theorems.hex_a2.hex_ef.Thm_GlobalTheory_EtC_toSheafify_loc_bij_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwMulOrder
namespace GlobalTheory.TwMulOrder
theorem _root_.solution : ∀ (q : ℕ) [NeZero q] (i j : ℤ) (W : Scheme.{0}) (ζ : Prim q Γ(W, ⊤)) (c : ℕ),
    c • (twGen i ζ ⊗ₜ[ULift.{1} (ZMod q)] twGen j ζ) = 0 → Loc W fun V _ => Nonempty V → q ∣ c := by
  intro q _ i j W ζ c h
  have hφ := toSheafify_loc_bij_lift (ZMod q) (Scheme.Γ ⋙ twF q j)
  have key := (tensor_loc_bij (ZMod q) (tw q i).obj (Scheme.Γ ⋙ twF q j) _
    (toSheafify Scheme.etaleTopology (Scheme.Γ ⋙ twF q j)) hφ.1 hφ.2.1 W).2
    (c • (twGen i ζ ⊗ₜ pgen q j ζ)) (by rw [map_nsmul, LinearMap.lTensor_tmul, twGen_eq]; exact h)
  refine loc_bind key fun V g hg => step_swap q i j V (ζ.map g.appTop.hom) c ?_
  rw [map_nsmul, TensorProduct.map_tmul, pgen_map, twGen_res] at hg
  exact hg
end GlobalTheory.TwMulOrder
