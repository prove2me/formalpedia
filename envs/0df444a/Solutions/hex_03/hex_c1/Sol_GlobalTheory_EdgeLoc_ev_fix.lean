-- Prove2me | solution 1 for GlobalTheory.EdgeLoc.ev_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:08:35.777337+00:00
-- url     : https://prove2.me/submissions/5c56956f-f613-4ed9-aa40-c38b3e6188fa

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_26.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPow
import Definitions.hex_2b.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CupKummerDlogModPrimePowLevelLStatement
import Definitions.hex_12.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricLevelH1CoboundaryStatement
import Definitions.hex_f9.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EdgeClassCupProductGeometricStatement
import Definitions.hex_99.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCocycleValueExpansionEqLogDerivSmulStatement
import Definitions.hex_b1.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GnFixZeta
import Theorems.hex_c1.hex_92.Thm_GlobalTheory_EdgeLoc_reb_fix
import Theorems.hex_43.hex_3a.Thm_GlobalTheory_K5_Basic_mem_gn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.EdgeLoc
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (O0 p) Ω]
namespace GlobalTheory.EdgeLoc
theorem _root_.solution {T : Tower p Ω} {L : ℕ} {ψ : O0 p →+* Ω} (hψ : IsReb T L ψ) {c : ℤ → Ω} {x x' : Ω}
    (h : Ev ψ c x x') {g : Gal p Ω} (hg : g ∈ Ggeo p Ω ⊓ Gn T L) : g x = x ∧ g x' = x' := by
  obtain ⟨hg1, hg2⟩ := Subgroup.mem_inf.1 hg
  have hq : g (T.qq L) = T.qq L := ((Basic.mem_gn T L g).1 hg2).2
  obtain ⟨d, e, a, he, -, rfl, rfl⟩ := h
  constructor <;>
  · rw [map_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [map_mul, hg1 _ (he t).2, reb_fix hψ hq]
end GlobalTheory.EdgeLoc
