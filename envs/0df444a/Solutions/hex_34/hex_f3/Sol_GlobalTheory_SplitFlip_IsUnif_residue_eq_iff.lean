-- Prove2me | solution 1 for GlobalTheory.SplitFlip.IsUnif.residue_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:40:14.632866+00:00
-- url     : https://prove2.me/submissions/fbf33191-49e6-40d8-8776-5601b6c26e8c

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_32.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslatesEqPrimFrameLat
import Theorems.hex_74.hex_a1.Thm_GlobalTheory_SplitFlip_IsUnif_irreducible
import Theorems.hex_93.hex_5d.Thm_GlobalTheory_SplitWeil_mem_cball_uniformiser


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.SplitFlip
open GlobalTheory.SplitWeil
variable {k : Type*} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {D : Type*}
namespace GlobalTheory.SplitFlip
namespace IsUnif
theorem _root_.solution {ϖ : kˣ} (hϖ : IsUnif ϖ) (x y : 𝒪[k]) :
    IsLocalRing.residue _ x = IsLocalRing.residue _ y ↔ (ϖ : k)⁻¹ * ((x : k) - y) ∈ 𝒪[k] := by
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ← mem_cball_uniformiser hϖ.irreducible (x := ϖ) rfl, Valuation.mem_integer_iff, map_mul, map_inv₀,
    inv_mul_le_iff₀ (zero_lt_iff.2 (by simp)), mul_one]
  rfl
end IsUnif
end GlobalTheory.SplitFlip
