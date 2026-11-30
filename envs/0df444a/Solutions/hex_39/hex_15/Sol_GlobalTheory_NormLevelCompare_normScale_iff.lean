-- Prove2me | solution 1 for GlobalTheory.NormLevelCompare.normScale_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:55:01.897489+00:00
-- url     : https://prove2.me/submissions/529d8690-70c4-4691-a678-30fdd10854d4

import Mathlib
import Definitions.hex_bb.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_AdelicScalarMultiplier
import Definitions.hex_2b.hex_bf.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_IdeleNormTraceForm
import Definitions.hex_c4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdeleEquivOfLocal
import Theorems.hex_8b.hex_40.Thm_GlobalTheory_NormLevelCompare_cj_tr
import Theorems.hex_f8.hex_10.Thm_GlobalTheory_NormLevelCompare_ue_val
import Theorems.hex_61.hex_09.Thm_GlobalTheory_NormLevelCompare_units_iff
import Theorems.hex_d4.hex_58.Thm_GlobalTheory_NormLevelCompare_ideleNorm_uK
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
theorem _root_.solution (s : (IndefiniteRowSideFullHecke.IdeleNormTraceForm.Adelic K)ˣ) (q : ℚˣ) :
    (0 < (q : ℚ) ∧ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.NormUnitCond (uK e K s) q) ↔ IndefiniteRowSideFullHecke.IdeleNormTraceForm.IsNormScale s q := by
  unfold IndefiniteRowSideFullHecke.AdelicScalarMultiplier.NormUnitCond IndefiniteRowSideFullHecke.IdeleNormTraceForm.IsNormScale
  refine and_congr_right fun _ => ?_
  have hv : ((ue e ((IndefiniteRowSideFullHecke.IdeleNormTraceForm.ideleNorm K s)⁻¹ * IndefiniteRowSideFullHecke.IdeleNormTraceForm.ratIdele q) : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Afˣ) :
      IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af) = (((IndefiniteRowSideFullHecke.AdelicScalarMultiplier.ideleNorm K (uK e K s))⁻¹ : IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Afˣ) :
        IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af) * algebraMap ℚ IndefiniteRowSideFullHecke.AdelicScalarMultiplier.Af q := by
    rw [ideleNorm_uK, map_mul, Units.val_mul, map_inv, ue_val]
    congr 1
    exact e.commutes _
  rw [← units_iff e he, ← hv]
  exact ⟨fun ⟨u, hu, h⟩ => Units.ext h ▸ hu, fun h => ⟨_, h, rfl⟩⟩
end GlobalTheory.NormLevelCompare
