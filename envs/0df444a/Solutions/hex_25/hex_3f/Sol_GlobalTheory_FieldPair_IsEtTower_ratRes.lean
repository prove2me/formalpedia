-- Prove2me | solution 1 for GlobalTheory.FieldPair.IsEtTower.ratRes
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T13:07:45.617304+00:00
-- url     : https://prove2.me/submissions/6a90c89d-02b6-4fe5-9611-9f9430375082

import Mathlib
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_bc.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DominatesIffIsLocalHom
import Theorems.hex_5e.hex_5f.Thm_GlobalTheory_FieldPair_nonUnit_coe_iff
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const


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
open GlobalTheory GlobalTheory.FieldPair
variable {k K L : Type} [Field k] [Field K] [Field L]
namespace GlobalTheory.FieldPair
namespace IsEtTower
theorem _root_.solution {cK : k →+* K} {R : Subring K} {cL : k →+* L} {T : Subring L}
    {r : ℕ} {ι : R →+* T} {ψ : T →+* R} {τ : Fin r → T} (h : IsEtTower cK R cL T ι ψ τ)
    (hR : RatRes cK R) : RatRes cL T := by
  intro t ht
  obtain ⟨a, ha⟩ := hR (ψ ⟨t, ht⟩) (ψ ⟨t, ht⟩).2
  refine ⟨a, ?_⟩
  have e : t - cL a = ((⟨t, ht⟩ - ι ⟨cK a, h.base.const_mem a⟩ : T) : L) := by
    rw [← h.const]; rfl
  rw [e, nonUnit_coe_iff]
  intro hu
  have hu' := hu.map ψ
  rw [map_sub, h.retr] at hu'
  exact (nonUnit_coe_iff _).1 ha hu'
end IsEtTower
end GlobalTheory.FieldPair
