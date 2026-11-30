-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.unitary_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:49:04.801135+00:00
-- url     : https://prove2.me/submissions/e388f20d-2727-4458-a3ae-696619203652

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_fa.hex_e5.Thm_GlobalTheory_NormLevelCompare_tr_bilinMap
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_af.hex_f7.Thm_GlobalTheory_NormLevelCompare_linear_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.NormLevelCompare.cj_tr

set_option autoImplicit false
open NumberField IsDedekindDomain TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.NormLevelCompare
variable (e : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af ≃ₐ[ℚ] IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af)
  (he : ∀ a, e a ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.zHat ↔ a ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.Zhat)
variable {E : Type} [Field E] [NumberField E]
  {W : Type} [AddCommGroup W] [Module ℚ W] [Module E W] [IsScalarTower ℚ E W]
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (h : W →ₗ[ℚ] W →ₗ[ℚ] E)
    (g : IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W ≃ₗ[IndefiniteRowSideFullHecke.IdeleNormTraceForm.Af] IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic W) :
    cj e W g ∈ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.unitaryGroup h ↔ g ∈ IndefiniteRowSideFullHecke.IdeleNormTraceForm.unitaryAd E h := by
  refine and_congr (linear_iff e g) ?_
  change (∀ x y, LinearMap.BilinMap.baseChange _ h (cj e W g x) (cj e W g y) =
    LinearMap.BilinMap.baseChange _ h x y) ↔ ∀ x y, LinearMap.BilinMap.baseChange _ h (g x) (g y) =
    LinearMap.BilinMap.baseChange _ h x y
  rw [(tr e W).surjective.forall₂]
  refine forall₂_congr fun x y => ?_
  rw [cj_tr, cj_tr, tr_bilinMap, tr_bilinMap]
  exact (tr e E).injective.eq_iff
end GlobalTheory.NormLevelCompare
