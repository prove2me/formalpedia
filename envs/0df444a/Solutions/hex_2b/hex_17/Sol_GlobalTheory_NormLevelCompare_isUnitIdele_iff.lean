-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.isUnitIdele_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:54:28.280042+00:00
-- url     : https://prove2.me/submissions/f7e3f362-dad7-497c-b62b-d676fc6614e9

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_95.hex_be.Thm_GlobalTheory_NormLevelCompare_hat_iff
import Theorems.hex_fa.hex_6b.Thm_GlobalTheory_NormLevelCompare_uK_val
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
variable {K : Type} [Field K] [NumberField K]
include he
namespace GlobalTheory.NormLevelCompare
theorem _root_.solution (s : (IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic K)ˣ) :
    IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsUnitIdele (uK e K s) ↔ IndefiniteRowSideFullHecke.IdeleNormTraceForm.IsUnitIdele s := by
  have hO : Set.range (algebraMap (𝓞 K) K) = {x : K | IsIntegral ℤ x} := by
    ext x
    exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  unfold IndefiniteRowSideFullHecke.AdelicScalarMultiplier.IsUnitIdele IndefiniteRowSideFullHecke.IdeleNormTraceForm.IsUnitIdele
  rw [hO, ← map_inv, uK_val, uK_val, hat_iff e he, hat_iff e he]
end GlobalTheory.NormLevelCompare
